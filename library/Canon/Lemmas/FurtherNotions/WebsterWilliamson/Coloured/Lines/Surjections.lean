import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.GeneralLines

/-!
# The lines on which a surjection does not vanish

Linear forms on a vector bundle that have no common linear relation are a surjection to a trivial
bundle. The powers of the Chern class of the tautological character, of degree less than the number
of the forms, are a basis of the classes on the lines where the forms have no common zero: these
lines are an affine bundle over the lines in the trivial bundle.

## Main definitions

* `WebsterWilliamson.QuotientStack.VectorBundle.Forms V n`: linear forms on a vector bundle.
* `WebsterWilliamson.QuotientStack.VectorBundle.Forms.nonzeroPart`: the lines where they have no
  common zero.

## Main results

* `WebsterWilliamson.QuotientStack.VectorBundle.Forms.isAffineBundle_vectorMap`: the affine bundle.
* `WebsterWilliamson.QuotientStack.VectorBundle.Forms.isExtBasis`: the basis.
-/

universe w

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson

namespace LinePair

variable {ι : Type} [Fintype ι] {n : ℕ} {A B : Type*} [CommRing A] [CommRing B]

/-- The vectors that a surjection `s` with section `t` takes to `v`. -/
def liftVector (s : Matrix (Fin n) ι A) (t : Matrix ι (Fin n) A) (v : Fin n → A) (a : ι → A) :
    ι → A :=
  t *ᵥ v + (a - t *ᵥ (s *ᵥ a))

variable {s : Matrix (Fin n) ι A} {t : Matrix ι (Fin n) A} (h : s * t = 1) {v w : Fin n → A}

include h in
/-- The surjection takes these vectors to `v`. -/
theorem mulVec_liftVector (v : Fin n → A) (a : ι → A) : s *ᵥ liftVector s t v a = v := by
  rw [liftVector, mulVec_add, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, one_mulVec, one_mulVec,
    sub_self, add_zero]

include h in
/-- Every vector over `v` is one of these for unique parameters with given image. -/
theorem existsUnique_liftVector {p : ι → A} (hp : s *ᵥ p = v) (b : Fin n → A) :
    ∃! a, liftVector s t v a = p ∧ s *ᵥ a = b := by
  refine ⟨p - t *ᵥ v + t *ᵥ b, ?_, ?_⟩
  · have h' : s *ᵥ (p - t *ᵥ v + t *ᵥ b) = b := by
      rw [mulVec_add, mulVec_sub, mulVec_mulVec, mulVec_mulVec, h, one_mulVec, one_mulVec, hp,
        sub_self, zero_add]
    refine ⟨?_, h'⟩
    dsimp only [liftVector]
    rw [h']
    abel
  · rintro a ⟨rfl, rfl⟩
    dsimp only [liftVector]
    abel

/-- The image of these vectors under a ring homomorphism. -/
theorem comp_liftVector (f : A →+* B) (a : ι → A) :
    f ∘ liftVector s t v a = liftVector (s.map f) (t.map f) (f ∘ v) (f ∘ a) := by
  have h₁ (x : Fin n → A) : f ∘ (t *ᵥ x) = t.map f *ᵥ (f ∘ x) := funext (f.map_mulVec t x)
  have h₂ : f ∘ (s *ᵥ a) = s.map f *ᵥ (f ∘ a) := funext (f.map_mulVec s a)
  dsimp only [liftVector]
  rw [← h₂, ← h₁, ← h₁]
  exact funext fun i ↦ by simp

omit s in
/-- The image under a ring homomorphism of the pairs with given vector. -/
theorem map_ofVector {v w a : ι → A} (h : w ⬝ᵥ v = 1) (f : A →+* B) {v' w' : ι → B}
    (h' : w' ⬝ᵥ v' = 1) (hv : f ∘ v = v') (hw : f ∘ w = w') :
    (ofVector h a).map f = ofVector h' (f ∘ a) := by
  subst hv hw
  refine LinePair.ext rfl (funext fun i ↦ ?_)
  have h₁ : f (a ⬝ᵥ v) = (f ∘ a) ⬝ᵥ (f ∘ v) := f.map_dotProduct ..
  change f (a i + (1 - a ⬝ᵥ v) * w i) = f (a i) + (1 - (f ∘ a) ⬝ᵥ (f ∘ v)) * f (w i)
  rw [map_add, map_mul, map_sub, map_one, h₁]

end LinePair

namespace QuotientStack.VectorBundle

section Points

variable {k : Type} [CommRing k] {S : QuotientStack k} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Invariant linear forms on a vector bundle. -/
structure Forms (V : VectorBundle S ι) (n : ℕ) where
  /-- The matrix of the forms at a point. -/
  value {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : Matrix (Fin n) ι A
  map_value {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (f : A →ₐ[k] B)
    (x : S.Points A) : (value x).map f = value (mapPoint f x)
  value_smul {A : Type} [CommRing A] [Algebra k A] (g : S.Group A) (x : S.Points A) :
    value (g • x) * (V.value A g).1 = value x

namespace Forms

variable {V : VectorBundle S ι} {n : ℕ} (σ : V.Forms n)

/-- The values of the forms on a line with a complement. -/
def map : Map V.lines (lineSum fun _ : Fin n ↦ gerbe.character S) where
  onGroup A _ _ := .id (S.Group A × Aˣ)
  onPoints {A} _ _ x := (x.1, σ.value x.1 *ᵥ (x.2 : LinePair ι A).vector)
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint {A B} _ _ _ _ f x := by
    refine Prod.ext rfl ?_
    have h := f.toRingHom.map_mulVec (σ.value x.1) (x.2 : LinePair ι A).vector
    exact (congrArg (· *ᵥ _) (σ.map_value f x.1).symm).trans (funext h).symm
  onPoints_smul {A} _ _ g x := by
    obtain ⟨g, u⟩ : S.Group A × Aˣ := g
    obtain ⟨x, p⟩ : S.Points A × LinePair ι A := x
    refine Prod.ext rfl ?_
    change σ.value (g • x) *ᵥ (u • ((V.value A g).1 *ᵥ p.vector)) = u • (σ.value x *ᵥ p.vector)
    rw [mulVec_smul, mulVec_mulVec, σ.value_smul]

/-- The lines on which the forms have no common zero. -/
def nonzeroPart : OpenPart V.lines :=
  FurtherNotions.WebsterWilliamson.openPreimage σ.map (lineSum.nonzeroPart _)

/-- The values of the forms on the lines where they have no common zero, on a product with an affine
space. -/
def vectorMap : Map
    (lineSum fun _ : Option (Fin n) ↦ (1 : Character (Weil.openSubstack σ.nonzeroPart)))
    (Weil.openSubstack (lineSum.nonzeroPart fun _ : Fin n ↦ gerbe.character S)) :=
  (FurtherNotions.WebsterWilliamson.openMap σ.map _).comp (lineSum.projection _)

/-- If the forms are a surjection, then their values on lines are an affine bundle over the vectors
without zeros. -/
theorem isAffineBundle_vectorMap (h : ∀ {A : Type} [CommRing A] [Algebra k A] (x : S.Points A),
    ∃ t : Matrix ι (Fin n) A, σ.value x * t = 1) : σ.vectorMap.IsAffineBundle (ι ⊕ ι) := by
  intro A _ _ y
  obtain ⟨y₀, v, w, hw, hy⟩ :
      ∃ (y₀ : S.Points A) (v w : Fin n → A), w ⬝ᵥ v = 1 ∧ y.1 = (y₀, v) := by
    obtain ⟨⟨y₀, v⟩, w, hw⟩ := y
    exact ⟨y₀, v, w, hw, rfl⟩
  obtain ⟨t, ht⟩ := h y₀
  have hf {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) :
      σ.value (mapPoint f y₀) * t.map f = 1 := by
    rw [← σ.map_value]
    exact (Matrix.map_mul (f := f.toRingHom)).symm.trans ((congrArg (·.map f) ht).trans
      (Matrix.map_one f (map_zero f) (map_one f)))
  have hf' {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) : (f ∘ w) ⬝ᵥ (f ∘ v) = 1 :=
    (f.toRingHom.map_dotProduct w v).symm.trans ((congrArg f hw).trans (map_one f))
  let P {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (c : ι ⊕ ι → C) : LinePair ι C :=
    LinePair.ofVector
      (v := LinePair.liftVector (σ.value (mapPoint f y₀)) (t.map f) (f ∘ v) (c ∘ .inl))
      (w := (f ∘ w) ᵥ* σ.value (mapPoint f y₀)) (by
        rw [← dotProduct_mulVec, LinePair.mulVec_liftVector (hf f), hf']) (c ∘ .inr)
  have hP {C : Type} [CommRing C] [Algebra k C] (f : A →ₐ[k] C) (c : ι ⊕ ι → C) :
      σ.value (mapPoint f y₀) *ᵥ (P f c).vector = f ∘ v := LinePair.mulVec_liftVector (hf f) _ _
  refine ⟨_, _, Map.IsUniversal.of_bijective (φ := σ.vectorMap) (y := y)
    (x := fun {C} _ _ f c ↦ lineSum.point _ ⟨(mapPoint f y₀, P f c), by
        refine ⟨f ∘ w, ?_⟩
        exact (congrArg (_ ⬝ᵥ ·) (hP f c)).trans (hf' f)⟩
      fun o ↦ o.elim ((c ∘ .inr) ⬝ᵥ (P f c).vector) (σ.value (mapPoint f y₀) *ᵥ (c ∘ .inl)))
      (fun _ _ _ ↦ Function.bijective_id) ?_ ?_ ?_⟩
  · intro C D _ _ _ _ g f c
    have h₀ : (σ.value (mapPoint f y₀)).map g = σ.value (mapPoint (g.comp f) y₀) := by
      rw [σ.map_value, mapPoint_comp]
    have h₁ : g ∘ (P f c).vector = (P (g.comp f) (g ∘ c)).vector := by
      refine (LinePair.comp_liftVector g.toRingHom _).trans ?_
      change LinePair.liftVector ((σ.value (mapPoint f y₀)).map g) _ _ _ = _
      rw [h₀]
      rfl
    have h₂ : (P f c).map g.toRingHom = P (g.comp f) (g ∘ c) := by
      refine LinePair.map_ofVector _ _ _ h₁ ?_
      refine (funext (g.toRingHom.map_vecMul _ _)).trans ?_
      change _ ᵥ* ((σ.value (mapPoint f y₀)).map g) = _
      rw [h₀]
      rfl
    refine Prod.ext (Subtype.ext (Prod.ext (mapPoint_comp g f y₀).symm h₂)) (funext fun o ↦ ?_)
    cases o with
    | none =>
      refine (g.toRingHom.map_dotProduct _ _).trans ?_
      exact congrArg (_ ⬝ᵥ ·) h₁
    | some i =>
      refine (g.toRingHom.map_mulVec _ _ i).trans ?_
      change (((σ.value (mapPoint f y₀)).map g) *ᵥ _) i = _
      rw [h₀]
      rfl
  · intro C _ _ f c
    refine Subtype.ext (Eq.trans ?_ (congrArg (mapPoint f) hy.symm))
    exact Prod.ext rfl (hP f c)
  · intro C _ _ f x' hx'
    obtain ⟨⟨⟨x, p⟩, hx⟩, s⟩ : {x : S.Points C × LinePair ι C // x ∈ σ.nonzeroPart.1 C} ×
      (Option (Fin n) → C) := x'
    have h₀ : (x, σ.value x *ᵥ p.vector) = (mapPoint f y₀, f ∘ v) :=
      congr(($hx').1).trans (congrArg (mapPoint f) hy)
    obtain rfl : x = mapPoint f y₀ := congr(($h₀).1)
    have h₂ : σ.value (mapPoint f y₀) *ᵥ p.vector = f ∘ v := congr(($h₀).2)
    obtain ⟨a, ⟨ha, ha'⟩, h₃⟩ := LinePair.existsUnique_liftVector (hf f) h₂ fun i ↦ s (some i)
    have h₄ : ((f ∘ w) ᵥ* σ.value (mapPoint f y₀)) ⬝ᵥ p.vector = 1 := by
      rw [← dotProduct_mulVec, h₂, hf']
    obtain ⟨b, ⟨hb, hb'⟩, h₅⟩ := LinePair.existsUnique_ofVector h₄ p rfl (s none)
    have key (c : ι ⊕ ι → C) (hc : (P f c).vector = p.vector) :
        P f c = LinePair.ofVector h₄ (c ∘ .inr) := by
      exact LinePair.ext hc (congrArg (fun u ↦ c ∘ .inr + (1 - (c ∘ .inr) ⬝ᵥ u) • _) hc)
    refine ⟨Sum.elim a b, ?_, fun c hc ↦ ?_⟩
    · have h₆ := (key (Sum.elim a b) ha).trans hb
      refine Prod.ext (Subtype.ext (Prod.ext rfl h₆)) (funext fun o ↦ ?_)
      cases o with
      | none => exact (congrArg (b ⬝ᵥ ·) ha).trans hb'
      | some i => exact congrFun ha' i
    · have h₆ : P f c = p := congr(($hc).1.1.2)
      have h₇ := congr(($hc).2)
      have h₈ : c ∘ .inl = a :=
        h₃ _ ⟨congrArg LinePair.vector h₆, funext fun i ↦ congrFun h₇ (some i)⟩
      have h₉ : c ∘ .inr = b := h₅ _ ⟨(key c congr(($h₆).vector)).symm.trans h₆, by
        rw [← h₆]
        exact congrFun h₇ none⟩
      rw [← h₈, ← h₉, Sum.elim_comp_inl_inr]

end Forms

end Points

namespace Forms

open Charts Abelian StatementNotions.EtaleCohomology

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {S : QuotientStack k} {ι : Type} [Fintype ι] [DecidableEq ι] {V : VectorBundle S ι} {n : ℕ}
  (σ : V.Forms n)

omit [Fintype k] in
/-- The map from the lines where the forms have no common zero is smooth. -/
theorem isSmooth_projection : (V.projection.comp σ.nonzeroPart.inclusion).IsSmooth :=
  V.isSmooth_projection.comp σ.nonzeroPart.isSmooth_inclusion

omit [Fintype k] in
theorem isSmooth_toGerbe : (V.toGerbe.comp σ.nonzeroPart.inclusion).IsSmooth :=
  V.isSmooth_toGerbe.comp σ.nonzeroPart.isSmooth_inclusion

variable (c : ChernClasses.{w} k F ℓ) (h : ∀ {A : Type} [CommRing A] [Algebra k A] (x : S.Points A),
    ∃ t : Matrix ι (Fin n) A, σ.value x * t = 1) (b : ℤ) (m : ℕ)

include h

/-- All classes on the lines where the forms have no common zero come from the gerbe of the base.
Those that vanish there are the multiples of a power of the Chern class. -/
theorem mapExtAddHom_toGerbe {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    {P : Sheaf (etaleTopology S.gerbe F) (ModuleCat.{0} ℤ_[ℓ])}
    (e : (inverseImage (gerbe.isSmooth_projection S) ℤ_[ℓ]).obj X ≅ P) : Function.Surjective
      ((inverseImage σ.isSmooth_toGerbe ℤ_[ℓ]).mapExtAddHom P (constantSheaf F ℓ ∅ b) m) ∧
        ∀ x : Ext P (constantSheaf F ℓ ∅ b) m,
          x.mapExactFunctor (inverseImage σ.isSmooth_toGerbe ℤ_[ℓ]) = 0 ↔
            c.IsMultiple (gerbe.character S) n x := by
  have hν : ((lineSum.projection fun _ : Fin n ↦ gerbe.character S).comp
      (lineSum.nonzeroPart fun _ : Fin n ↦ gerbe.character S).inclusion).IsSmooth :=
    (lineSum.isAffineBundle_projection _).isSmooth.comp (lineSum.nonzeroPart _).isSmooth_inclusion
  have hψ := σ.isAffineBundle_vectorMap h
  have hq := lineSum.isAffineBundle_projection fun _ : Option (Fin n) ↦
    (1 : Character (Weil.openSubstack σ.nonzeroPart))
  have hπ : ((V.toGerbe.comp σ.nonzeroPart.inclusion).comp (lineSum.projection
      fun _ : Option (Fin n) ↦ (1 : Character (Weil.openSubstack σ.nonzeroPart)))).IsSmooth :=
    σ.isSmooth_toGerbe.comp hq.isSmooth
  have h₁ := lineSum.mapExtAddHom_nonzeroPart (fun _ : Fin n ↦ gerbe.character S) c P
    (fun _ _ _ hb _ ↦ gerbe.eq_zero_of_comp_character c e hb rfl) hν rfl b m
  have h₂ := mapExtAddHom_comp_of_isAffineBundle hν hψ hπ rfl P b m
  have h₃ := mapExtAddHom_comp_of_isAffineBundle σ.isSmooth_toGerbe hq hπ rfl P b m
  exact ⟨h₃.1.1 (h₂.1.2 h₁.1), fun x ↦ (h₃.2 x).symm.trans ((h₂.2 x).trans
    ((h₁.2 x).trans (c.mem_multiples_iff _)))⟩

/-- The power of the Chern class of the tautological character with the number of the forms as
exponent is zero. -/
theorem pow_eq_zero {b b' : ℤ} (hb : b + n = b') :
    c.pow (V.lineCharacter.pullback σ.nonzeroPart.inclusion) n hb = 0 := by
  refine (c.twistMap_pow (χ := gerbe.character S) σ.isSmooth_toGerbe rfl hb).symm.trans ?_
  have h' := (σ.mapExtAddHom_toGerbe c h b' (2 * n)
    (constantIso F (gerbe.isSmooth_projection S) ℓ b)).2 (c.pow (gerbe.character S) n hb)
  rw [twistMap_apply, h'.2 (.inr ⟨b, 0, hb, zero_add _, Ext.mk₀ (𝟙 _), Ext.mk₀_id_comp _⟩),
    Ext.zero_comp, Ext.comp_zero]

/-- **The lines on which a surjection does not vanish**: the powers of the Chern class of the
tautological character, below the number of the forms, are a basis of the classes. -/
theorem isExtBasis (X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) :
    IsExtBasis (inverseImage σ.isSmooth_projection ℤ_[ℓ]) (fun i : Fin n ↦ c.inverseImagePow
      (V.lineCharacter.pullback σ.nonzeroPart.inclusion) σ.isSmooth_projection b i) X m := by
  intro w
  obtain ⟨h₁, h₂⟩ := σ.mapExtAddHom_toGerbe c h b m (.refl _)
  obtain ⟨r, hr, hr', h⟩ := exists_map_extTerm (@gerbe.isSmooth_projection _ _ S)
    @σ.isSmooth_toGerbe @σ.isSmooth_projection rfl X b m c
  obtain ⟨z, rfl⟩ := hr.2 h₁ w
  refine (existsUnique_congr fun y ↦ ?_).1 (gerbe.existsUnique_pow c (.refl _) n z)
  rw [← h₂, ← hr', map_sub, map_sum, sub_eq_zero, eq_comm]
  exact Eq.congr_left (Finset.sum_congr rfl fun i _ ↦
    (congrArg r (gerbe.powTerm_refl c i (y i))).trans (h _ i (y i)))

end Forms

end QuotientStack.VectorBundle

end WebsterWilliamson
