/-
Filtrations of complexes with graded pieces split along a finite set, and their steps.
-/
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SquareZero.FourTermMap
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

/-!
# Split towers of complexes

A decreasing filtration of a complex by subcomplexes whose successive quotients are split along a
finite set graded by a height.  The connecting maps of the successive quotients have components
between the pieces.  Three exact functors in a short exact sequence `G₁ ⟶ GX ⟶ G₀` take such a
tower of `B` to one of `GX B`, whose pieces are the images of the old ones under `G₀` and, one
higher, under `G₁`.

## Main definitions

* `FloerLinks.SplitTower`, `FloerLinks.SplitTower.connecting`,
  `FloerLinks.SplitTower.component`
* `FloerLinks.FunctorStep`, `FloerLinks.SplitTower.step`
-/

universe w₁ w₂ v v' u u'

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace FloerLinks

/-- The pushout of a short exact sequence along a map out of its first term. -/
abbrev pushRow {A : Type u} [Category.{v} A] [Abelian A] (S : ShortComplex A) {Z : A}
    (g : S.X₁ ⟶ Z) : ShortComplex A :=
  ShortComplex.mk (pushout.inl g S.f) (pushout.desc 0 S.g (by simp))
    (pushout.inl_desc _ _ _)

/-- The pushout of a short exact sequence is short exact. -/
theorem shortExact_pushRow {A : Type u} [Category.{v} A] [Abelian A] {S : ShortComplex A}
    (hS : S.ShortExact) {Z : A} (g : S.X₁ ⟶ Z) : (pushRow S g).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hd : pushout.inr g S.f ≫ pushout.desc 0 S.g (by simp) = S.g := pushout.inr_desc _ _ _
  have he : Epi (pushRow S g).g := epi_of_epi_fac hd
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ _ _ (fun {T} k hk => hS.exact.desc (pushout.inr g S.f ≫ k) ?_)
      (fun {T} k hk => ?_) fun {T} k hk m hm => ?_)) inferInstance he
  · rw [← assoc, ← pushout.condition, assoc, hk, comp_zero]
  · refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, zero_comp]
      exact hk.symm
    · rw [pushout.inr_desc_assoc]
      exact hS.exact.g_desc _ _
  · rw [← cancel_epi (pushRow S g).g]
    refine hm.trans (pushout.hom_ext ?_ ?_).symm
    · rw [pushout.inl_desc_assoc, zero_comp]
      exact hk.symm
    · rw [pushout.inr_desc_assoc]
      exact hS.exact.g_desc _ _

/-- A short exact sequence maps to its pushout. -/
def toPushRow {A : Type u} [Category.{v} A] [Abelian A] (S : ShortComplex A) {Z : A}
    (g : S.X₁ ⟶ Z) : S ⟶ pushRow S g where
  τ₁ := g
  τ₂ := pushout.inr g S.f
  τ₃ := 𝟙 _
  comm₁₂ := pushout.condition
  comm₂₃ := (pushout.inr_desc _ _ _).trans (comp_id _).symm

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A tower over `B` with successive quotients split along the graded set `ι`. -/
structure SplitTower (ι : Type) [Fintype ι] (ht : ι → ℤ) (B : CochainComplex C ℤ) where
  /-- The steps of the filtration. -/
  F : ℤ → CochainComplex C ℤ
  /-- The successive quotients. -/
  gr : ℤ → CochainComplex C ℤ
  /-- A step in the one before it. -/
  incl : ∀ r r', r + 1 = r' → (F r' ⟶ F r)
  /-- A step onto its quotient. -/
  proj : ∀ r, F r ⟶ gr r
  incl_proj : ∀ r r' h, incl r r' h ≫ proj r = 0
  shortExact : ∀ r r' h, (ShortComplex.mk (incl r r' h) (proj r) (incl_proj r r' h)).ShortExact
  top : ∃ c, ∀ r, c < r → IsZero (F r)
  neg : ∀ r, r < 0 → IsZero (gr r)
  /-- The complex is the step at zero. -/
  base : B ≅ F 0
  /-- The pieces. -/
  piece : ι → CochainComplex C ℤ
  /-- A piece into the quotients. -/
  inj : ∀ x r, piece x ⟶ gr r
  /-- The quotients onto a piece. -/
  prj : ∀ x r, gr r ⟶ piece x
  inj_eq_zero : ∀ x r, ht x ≠ r → inj x r = 0
  prj_eq_zero : ∀ x r, ht x ≠ r → prj x r = 0
  inj_prj : ∀ x r, ht x = r → inj x r ≫ prj x r = 𝟙 _
  inj_prj_ne : ∀ x y r, x ≠ y → inj x r ≫ prj y r = 0
  total : ∀ r, ∑ x, prj x r ≫ inj x r = 𝟙 (gr r)

namespace SplitTower

variable {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ}

attribute [reassoc (attr := simp)] incl_proj

section Components

variable [HasDerivedCategory.{w₁} C] (T : SplitTower ι ht B)

/-- The connecting map of two successive quotients. -/
def connecting (r r' : ℤ) (h : r + 1 = r') :
    Q.obj (T.gr r) ⟶ (Q.obj (T.gr r'))⟦(1 : ℤ)⟧ :=
  triangleOfSESδ (T.shortExact r r' h) ≫ (Q.map (T.proj r'))⟦(1 : ℤ)⟧'

/-- Its component between two pieces. -/
def component (x y : ι) : Q.obj (T.piece x) ⟶ (Q.obj (T.piece y))⟦(1 : ℤ)⟧ :=
  Q.map (T.inj x (ht x)) ≫ T.connecting (ht x) (ht x + 1) rfl ≫
    (Q.map (T.prj y (ht x + 1)))⟦(1 : ℤ)⟧'

end Components

/-- The step below zero has the same subcomplex. -/
theorem isIso_incl_neg (T : SplitTower ι ht B) (r r' : ℤ) (h : r + 1 = r') (hr : r < 0) :
    IsIso (T.incl r r' h) := by
  have hS := T.shortExact r r' h
  exact (hS.isIso_f_iff).2 (T.neg r hr)

end SplitTower

variable {C' : Type u'} [Category.{v'} C'] [Abelian C']

variable (C C') in
/-- A natural short exact sequence of exact functors of complexes. -/
structure FunctorStep where
  /-- The subfunctor. -/
  G₁ : CochainComplex C ℤ ⥤ CochainComplex C' ℤ
  /-- The functor in the middle. -/
  GX : CochainComplex C ℤ ⥤ CochainComplex C' ℤ
  /-- The quotient. -/
  G₀ : CochainComplex C ℤ ⥤ CochainComplex C' ℤ
  additive₁ : G₁.Additive
  additiveX : GX.Additive
  additive₀ : G₀.Additive
  exact₁ : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map G₁).ShortExact
  exactX : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map GX).ShortExact
  exact₀ : ∀ S : ShortComplex (CochainComplex C ℤ), S.ShortExact → (S.map G₀).ShortExact
  /-- The inclusion. -/
  a : G₁ ⟶ GX
  /-- The projection. -/
  b : GX ⟶ G₀
  zero : ∀ K, a.app K ≫ b.app K = 0
  shortExact : ∀ K, (ShortComplex.mk (a.app K) (b.app K) (zero K)).ShortExact

/-- The subfunctor of a step is additive. -/
instance (Φ : FunctorStep C C') : Φ.G₁.Additive := Φ.additive₁

/-- The middle functor of a step is additive. -/
instance (Φ : FunctorStep C C') : Φ.GX.Additive := Φ.additiveX

/-- The quotient functor of a step is additive. -/
instance (Φ : FunctorStep C C') : Φ.G₀.Additive := Φ.additive₀

attribute [reassoc (attr := simp)] FunctorStep.zero

namespace FunctorStep

variable (Φ : FunctorStep C C')

/-- The sequence at one complex. -/
abbrev seq (K : CochainComplex C ℤ) : ShortComplex (CochainComplex C' ℤ) :=
  ShortComplex.mk (Φ.a.app K) (Φ.b.app K) (Φ.zero K)

/-- The map of the sequences at two complexes. -/
def seqMap {K L : CochainComplex C ℤ} (f : K ⟶ L) : Φ.seq K ⟶ Φ.seq L where
  τ₁ := Φ.G₁.map f
  τ₂ := Φ.GX.map f
  τ₃ := Φ.G₀.map f
  comm₁₂ := Φ.a.naturality f
  comm₂₃ := Φ.b.naturality f

end FunctorStep

namespace SplitTower

variable {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ} (T : SplitTower ι ht B)
  (Φ : FunctorStep C C')

/-- The new steps, as pushouts. -/
abbrev stepF (r : ℤ) : CochainComplex C' ℤ :=
  pushout (Φ.G₁.map (T.incl (r - 1) r (sub_add_cancel r 1))) (Φ.a.app (T.F r))

/-- The new quotients. -/
abbrev stepGr (r : ℤ) : CochainComplex C' ℤ := Φ.G₁.obj (T.gr (r - 1)) ⊞ Φ.G₀.obj (T.gr r)

/-- The image of the step one lower under the subfunctor. -/
def stepLeft (r : ℤ) : Φ.G₁.obj (T.F (r - 1)) ⟶ T.stepF Φ r := pushout.inl _ _

/-- The image of the step under the middle functor. -/
def stepRight (r : ℤ) : Φ.GX.obj (T.F r) ⟶ T.stepF Φ r := pushout.inr _ _

@[reassoc]
theorem step_condition (r : ℤ) :
    Φ.G₁.map (T.incl (r - 1) r (sub_add_cancel r 1)) ≫ T.stepLeft Φ r =
      Φ.a.app (T.F r) ≫ T.stepRight Φ r :=
  pushout.condition

variable {T Φ} in
theorem step_hom_ext {r : ℤ} {W : CochainComplex C' ℤ} {f g : T.stepF Φ r ⟶ W}
    (h₁ : T.stepLeft Φ r ≫ f = T.stepLeft Φ r ≫ g)
    (h₂ : T.stepRight Φ r ≫ f = T.stepRight Φ r ≫ g) : f = g :=
  pushout.hom_ext h₁ h₂

/-- A new step onto the image of the step under the quotient functor. -/
def stepQuot (r : ℤ) : T.stepF Φ r ⟶ Φ.G₀.obj (T.F r) :=
  pushout.desc 0 (Φ.b.app (T.F r)) (by simp)

@[reassoc (attr := simp)]
theorem stepLeft_stepQuot (r : ℤ) : T.stepLeft Φ r ≫ T.stepQuot Φ r = 0 :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem stepRight_stepQuot (r : ℤ) : T.stepRight Φ r ≫ T.stepQuot Φ r = Φ.b.app (T.F r) :=
  pushout.inr_desc _ _ _

/-- A new step is an extension of the two images. -/
theorem shortExact_stepRow (r : ℤ) :
    (ShortComplex.mk _ _ (T.stepLeft_stepQuot Φ r)).ShortExact :=
  shortExact_pushRow (Φ.shortExact (T.F r)) (Φ.G₁.map (T.incl (r - 1) r (sub_add_cancel r 1)))

/-- A new step in the one before it. -/
def stepIncl (r r' : ℤ) (h : r + 1 = r') : T.stepF Φ r' ⟶ T.stepF Φ r :=
  pushout.desc (Φ.G₁.map (T.incl (r - 1) (r' - 1) (by omega)) ≫ T.stepLeft Φ r)
    (Φ.GX.map (T.incl r r' h) ≫ T.stepRight Φ r) (by
      obtain rfl : r' - 1 = r := by omega
      have hn := Φ.a.naturality (T.incl (r' - 1) r' h)
      rw [← reassoc_of% hn, T.step_condition Φ])

@[reassoc (attr := simp)]
theorem stepLeft_stepIncl (r r' : ℤ) (h : r + 1 = r') :
    T.stepLeft Φ r' ≫ T.stepIncl Φ r r' h =
      Φ.G₁.map (T.incl (r - 1) (r' - 1) (by omega)) ≫ T.stepLeft Φ r :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem stepRight_stepIncl (r r' : ℤ) (h : r + 1 = r') :
    T.stepRight Φ r' ≫ T.stepIncl Φ r r' h = Φ.GX.map (T.incl r r' h) ≫ T.stepRight Φ r :=
  pushout.inr_desc _ _ _

@[reassoc]
theorem stepIncl_stepQuot (r r' : ℤ) (h : r + 1 = r') :
    T.stepIncl Φ r r' h ≫ T.stepQuot Φ r = T.stepQuot Φ r' ≫ Φ.G₀.map (T.incl r r' h) :=
  step_hom_ext (by simp) (by simp)

/-- A new step onto its quotient. -/
def stepProj (r : ℤ) : T.stepF Φ r ⟶ T.stepGr Φ r :=
  pushout.desc (Φ.G₁.map (T.proj (r - 1)) ≫ biprod.inl)
    (Φ.GX.map (T.proj r) ≫ Φ.b.app _ ≫ biprod.inr) (by
      rw [← Φ.G₁.map_comp_assoc, T.incl_proj, Functor.map_zero, zero_comp]
      have hn := Φ.a.naturality (T.proj r)
      rw [← reassoc_of% hn, Φ.zero_assoc, zero_comp, comp_zero])

@[reassoc (attr := simp)]
theorem stepLeft_stepProj (r : ℤ) :
    T.stepLeft Φ r ≫ T.stepProj Φ r = Φ.G₁.map (T.proj (r - 1)) ≫ biprod.inl :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem stepRight_stepProj (r : ℤ) :
    T.stepRight Φ r ≫ T.stepProj Φ r = Φ.GX.map (T.proj r) ≫ Φ.b.app _ ≫ biprod.inr :=
  pushout.inr_desc _ _ _

theorem stepIncl_stepProj (r r' : ℤ) (h : r + 1 = r') :
    T.stepIncl Φ r r' h ≫ T.stepProj Φ r = 0 :=
  step_hom_ext (by simp [← Functor.map_comp_assoc]) (by simp [← Functor.map_comp_assoc])

/-- The new filtration has the new quotients. -/
theorem shortExact_step (r r' : ℤ) (h : r + 1 = r') :
    (ShortComplex.mk _ _ (T.stepIncl_stepProj Φ r r' h)).ShortExact := by
  have hE₁ := Φ.exact₁ _ (T.shortExact (r - 1) (r' - 1) (by omega))
  have hEX := Φ.exactX _ (T.shortExact r r' h)
  have hE₀ := Φ.exact₀ _ (T.shortExact r r' h)
  have : Mono (Φ.G₁.map (T.incl (r - 1) (r' - 1) (by omega))) := hE₁.mono_f
  have : Mono (Φ.G₀.map (T.incl r r' h)) := hE₀.mono_f
  have : Epi (Φ.G₁.map (T.proj (r - 1))) := hE₁.epi_g
  have : Epi (Φ.GX.map (T.proj r)) := hEX.epi_g
  have : Epi (Φ.b.app (T.gr r)) := (Φ.shortExact (T.gr r)).epi_g
  have : Mono (T.stepLeft Φ r) := (T.shortExact_stepRow Φ r).mono_f
  have hm : Mono (T.stepIncl Φ r r' h) := Preadditive.mono_of_cancel_zero _ fun {W} k hk => by
    have h₁ : k ≫ T.stepQuot Φ r' = 0 := by
      rw [← cancel_mono (Φ.G₀.map (T.incl r r' h)), zero_comp, assoc, ← T.stepIncl_stepQuot Φ,
        reassoc_of% hk, zero_comp]
    obtain ⟨l, rfl⟩ : ∃ l, l ≫ T.stepLeft Φ r' = k :=
      have : Mono (T.stepLeft Φ r') := (T.shortExact_stepRow Φ r').mono_f
      ⟨_, (T.shortExact_stepRow Φ r').exact.lift_f k h₁⟩
    rw [assoc, T.stepLeft_stepIncl Φ] at hk
    have hl : l = 0 :=
      zero_of_comp_mono _ (zero_of_comp_mono (T.stepLeft Φ r) (by rw [assoc]; exact hk))
    rw [hl, zero_comp]
  have hepi : Epi (T.stepProj Φ r) := Preadditive.epi_of_cancel_zero _ fun {W} k hk => by
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [comp_zero, ← cancel_epi (Φ.G₁.map (T.proj (r - 1))), comp_zero,
        ← T.stepLeft_stepProj_assoc Φ, hk, comp_zero]
    · rw [comp_zero, ← cancel_epi (Φ.b.app (T.gr r)), comp_zero,
        ← cancel_epi (Φ.GX.map (T.proj r)), comp_zero, ← T.stepRight_stepProj_assoc Φ, hk,
        comp_zero]
  have : Epi (Φ.G₁.map (T.proj r)) := (Φ.exact₁ _ (T.shortExact r (r + 1) rfl)).epi_g
  have := hE₁.epi_g
  have := hEX.epi_g
  have := (Φ.shortExact (T.gr r)).epi_g
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (CokernelCofork.IsColimit.ofπ' (T.stepProj Φ r) (T.stepIncl_stepProj Φ r r' h)
      fun {W} k hk => ?_)) hm hepi
  have hl : Φ.G₁.map (T.incl (r - 1) (r' - 1) (by omega)) ≫ T.stepLeft Φ r ≫ k = 0 := by
    rw [← T.stepLeft_stepIncl_assoc Φ r r' h, hk, comp_zero]
  have hr : Φ.GX.map (T.incl r r' h) ≫ T.stepRight Φ r ≫ k = 0 := by
    rw [← T.stepRight_stepIncl_assoc Φ r r' h, hk, comp_zero]
  let k₁ : Φ.G₁.obj (T.gr (r - 1)) ⟶ W := hE₁.exact.desc (T.stepLeft Φ r ≫ k) hl
  have hk₁ : Φ.G₁.map (T.proj (r - 1)) ≫ k₁ = T.stepLeft Φ r ≫ k := hE₁.exact.g_desc _ _
  let k₂ : Φ.GX.obj (T.gr r) ⟶ W := hEX.exact.desc (T.stepRight Φ r ≫ k) hr
  have hk₂ : Φ.GX.map (T.proj r) ≫ k₂ = T.stepRight Φ r ≫ k := hEX.exact.g_desc _ _
  have hz : Φ.a.app (T.gr r) ≫ k₂ = 0 := by
    have hn := Φ.a.naturality (T.proj r)
    rw [← cancel_epi (Φ.G₁.map (T.proj r)), comp_zero, reassoc_of% hn, hk₂,
      ← T.step_condition_assoc Φ, ← hk₁, ← Φ.G₁.map_comp_assoc, T.incl_proj, Functor.map_zero,
      zero_comp]
  let k₃ : Φ.G₀.obj (T.gr r) ⟶ W := (Φ.shortExact (T.gr r)).exact.desc k₂ hz
  have hk₃ : Φ.b.app (T.gr r) ≫ k₃ = k₂ := (Φ.shortExact (T.gr r)).exact.g_desc k₂ hz
  exact ⟨biprod.desc k₁ k₃, step_hom_ext (by simp [hk₁]) (by simp [hk₃, hk₂])⟩

/-- The height of the pieces of the new tower. -/
abbrev stepHeight (ht : ι → ℤ) : ι ⊕ ι → ℤ := Sum.elim ht fun x => ht x + 1

/-- The new pieces. -/
abbrev stepPiece : ι ⊕ ι → CochainComplex C' ℤ :=
  Sum.elim (fun x => Φ.G₀.obj (T.piece x)) fun x => Φ.G₁.obj (T.piece x)

/-- A new piece into the new quotients. -/
def stepInj : ∀ x r, T.stepPiece Φ x ⟶ T.stepGr Φ r
  | .inl x, r => Φ.G₀.map (T.inj x r) ≫ biprod.inr
  | .inr x, r => Φ.G₁.map (T.inj x (r - 1)) ≫ biprod.inl

/-- The new quotients onto a new piece. -/
def stepPrj : ∀ x r, T.stepGr Φ r ⟶ T.stepPiece Φ x
  | .inl x, r => biprod.snd ≫ Φ.G₀.map (T.prj x r)
  | .inr x, r => biprod.fst ≫ Φ.G₁.map (T.prj x (r - 1))

/-- **The step of a tower along a short exact sequence of functors.** -/
def step : SplitTower (ι ⊕ ι) (stepHeight ht) (Φ.GX.obj B) where
  F := T.stepF Φ
  gr := T.stepGr Φ
  incl := T.stepIncl Φ
  proj := T.stepProj Φ
  incl_proj := T.stepIncl_stepProj Φ
  shortExact := T.shortExact_step Φ
  top := by
    obtain ⟨c, hc⟩ := T.top
    refine ⟨c + 1, fun r hr => (IsZero.iff_id_eq_zero _).2 (step_hom_ext ?_ ?_)⟩
    · exact (Φ.G₁.map_isZero (hc (r - 1) (by omega))).eq_of_src _ _
    · exact (Φ.GX.map_isZero (hc r (by omega))).eq_of_src _ _
  neg r hr := (biprod_isZero_iff _ _).2
    ⟨Φ.G₁.map_isZero (T.neg _ (by omega)), Φ.G₀.map_isZero (T.neg _ hr)⟩
  base :=
    haveI := T.isIso_incl_neg (0 - 1) 0 (sub_add_cancel 0 1) (by norm_num)
    Φ.GX.mapIso T.base ≪≫ asIso (pushout.inr (Φ.G₁.map (T.incl (0 - 1) 0 (sub_add_cancel 0 1)))
      (Φ.a.app (T.F 0)))
  piece := T.stepPiece Φ
  inj := T.stepInj Φ
  prj := T.stepPrj Φ
  inj_eq_zero := by
    rintro (x | x) r h
    · show Φ.G₀.map (T.inj x r) ≫ biprod.inr = 0
      rw [T.inj_eq_zero x r h, Functor.map_zero, zero_comp]
    · show Φ.G₁.map (T.inj x (r - 1)) ≫ biprod.inl = 0
      have h' : ht x ≠ r - 1 := fun e => h (show ht x + 1 = r by omega)
      rw [T.inj_eq_zero x _ h', Functor.map_zero, zero_comp]
  prj_eq_zero := by
    rintro (x | x) r h
    · show biprod.snd ≫ Φ.G₀.map (T.prj x r) = 0
      rw [T.prj_eq_zero x r h, Functor.map_zero, comp_zero]
    · show biprod.fst ≫ Φ.G₁.map (T.prj x (r - 1)) = 0
      have h' : ht x ≠ r - 1 := fun e => h (show ht x + 1 = r by omega)
      rw [T.prj_eq_zero x _ h', Functor.map_zero, comp_zero]
  inj_prj := by
    rintro (x | x) r h
    · show (Φ.G₀.map (T.inj x r) ≫ biprod.inr) ≫ biprod.snd ≫ Φ.G₀.map (T.prj x r) =
        𝟙 (Φ.G₀.obj (T.piece x))
      simp [← Functor.map_comp, T.inj_prj x r h]
    · show (Φ.G₁.map (T.inj x (r - 1)) ≫ biprod.inl) ≫ biprod.fst ≫
        Φ.G₁.map (T.prj x (r - 1)) = 𝟙 (Φ.G₁.obj (T.piece x))
      have h' : ht x = r - 1 := by
        change ht x + 1 = r at h
        omega
      simp [← Functor.map_comp, T.inj_prj x _ h']
  inj_prj_ne := by
    rintro (x | x) (y | y) r h
    · show (Φ.G₀.map (T.inj x r) ≫ biprod.inr) ≫ biprod.snd ≫ Φ.G₀.map (T.prj y r) = 0
      simp [← Functor.map_comp, T.inj_prj_ne x y r fun e => h (e ▸ rfl)]
    · show (Φ.G₀.map (T.inj x r) ≫ biprod.inr) ≫ biprod.fst ≫ Φ.G₁.map (T.prj y (r - 1)) = 0
      simp
    · show (Φ.G₁.map (T.inj x (r - 1)) ≫ biprod.inl) ≫ biprod.snd ≫ Φ.G₀.map (T.prj y r) = 0
      simp
    · show (Φ.G₁.map (T.inj x (r - 1)) ≫ biprod.inl) ≫ biprod.fst ≫
        Φ.G₁.map (T.prj y (r - 1)) = 0
      simp [← Functor.map_comp, T.inj_prj_ne x y (r - 1) fun e => h (e ▸ rfl)]
  total r := by
    rw [Fintype.sum_sum_type]
    show (∑ x, (biprod.snd ≫ Φ.G₀.map (T.prj x r)) ≫ Φ.G₀.map (T.inj x r) ≫ biprod.inr) +
      (∑ x, (biprod.fst ≫ Φ.G₁.map (T.prj x (r - 1))) ≫ Φ.G₁.map (T.inj x (r - 1)) ≫ biprod.inl) =
        𝟙 (T.stepGr Φ r)
    simp only [assoc, ← Functor.map_comp_assoc, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ← Functor.map_sum, T.total]
    erw [Φ.G₀.map_id, Φ.G₁.map_id, id_comp, id_comp]
    rw [add_comm]
    exact biprod.total

section Components

variable [HasDerivedCategory.{w₂} C']

omit [HasDerivedCategory.{w₂} C'] in
@[reassoc]
theorem stepProj_snd (r : ℤ) :
    T.stepProj Φ r ≫ biprod.snd = T.stepQuot Φ r ≫ Φ.G₀.map (T.proj r) :=
  step_hom_ext (by simp) (by simp)

/-- The new connecting map followed by the quotient is the image of the old one. -/
theorem connecting_step_snd (r r' : ℤ) (h : r + 1 = r') :
    (T.step Φ).connecting r r' h ≫
        (Q.map (biprod.snd : T.stepGr Φ r' ⟶ Φ.G₀.obj (T.gr r')))⟦(1 : ℤ)⟧' =
      Q.map (biprod.snd : T.stepGr Φ r ⟶ Φ.G₀.obj (T.gr r)) ≫
        triangleOfSESδ (Φ.exact₀ _ (T.shortExact r r' h)) ≫
          (Q.map (Φ.G₀.map (T.proj r')))⟦(1 : ℤ)⟧' := by
  have hn := triangleOfSESδ_naturality (T.shortExact_step Φ r r' h)
    (Φ.exact₀ _ (T.shortExact r r' h))
    { τ₁ := T.stepQuot Φ r', τ₂ := T.stepQuot Φ r, τ₃ := biprod.snd
      comm₁₂ := (T.stepIncl_stepQuot Φ r r' h).symm
      comm₂₃ := (T.stepProj_snd Φ r).symm }
  dsimp only [connecting, step]
  rw [assoc, ← Functor.map_comp, ← Q.map_comp, T.stepProj_snd Φ r', Q.map_comp, Functor.map_comp,
    ← assoc]
  exact (congrArg (· ≫ _) hn).trans (assoc _ _ _)

/-- The new connecting map on the subfunctor is the image of the old one. -/
theorem inl_connecting_step (r r' : ℤ) (h : r + 1 = r') :
    Q.map (biprod.inl : Φ.G₁.obj (T.gr (r - 1)) ⟶ T.stepGr Φ r) ≫
        (T.step Φ).connecting r r' h =
      triangleOfSESδ (Φ.exact₁ _ (T.shortExact (r - 1) (r' - 1) (by omega))) ≫
        (Q.map (Φ.G₁.map (T.proj (r' - 1))))⟦(1 : ℤ)⟧' ≫
          (Q.map (biprod.inl : _ ⟶ T.stepGr Φ r'))⟦(1 : ℤ)⟧' := by
  have hn := triangleOfSESδ_naturality
    (Φ.exact₁ _ (T.shortExact (r - 1) (r' - 1) (by omega))) (T.shortExact_step Φ r r' h)
    { τ₁ := T.stepLeft Φ r', τ₂ := T.stepLeft Φ r, τ₃ := biprod.inl
      comm₁₂ := T.stepLeft_stepIncl Φ r r' h
      comm₂₃ := T.stepLeft_stepProj Φ r }
  have e : (Q.map (T.stepLeft Φ r'))⟦(1 : ℤ)⟧' ≫ (Q.map (T.stepProj Φ r'))⟦(1 : ℤ)⟧' =
      (Q.map (Φ.G₁.map (T.proj (r' - 1))))⟦(1 : ℤ)⟧' ≫
        (Q.map (biprod.inl : _ ⟶ T.stepGr Φ r'))⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Q.map_comp, T.stepLeft_stepProj Φ, Q.map_comp, Functor.map_comp]
  exact (assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn.symm).trans ((assoc _ _ _).trans
    (congrArg (_ ≫ ·) e)))

/-- **The new component between a quotient and the subfunctor one higher is the connecting map of
the sequence of functors.** -/
theorem inr_connecting_step_fst (r r' : ℤ) (h : r + 1 = r') (hr : r' - 1 = r) :
    Q.map (biprod.inr : Φ.G₀.obj (T.gr r) ⟶ T.stepGr Φ r) ≫
        (T.step Φ).connecting r r' h ≫
          (Q.map ((biprod.fst : T.stepGr Φ r' ⟶ _) ≫
            Φ.G₁.map (eqToHom (congrArg T.gr hr))))⟦(1 : ℤ)⟧' =
      triangleOfSESδ (Φ.shortExact (T.gr r)) := by
  let t : T.stepF Φ r' ⟶ Φ.G₁.obj (T.gr r) :=
    T.stepProj Φ r' ≫ biprod.fst ≫ Φ.G₁.map (eqToHom (congrArg T.gr hr))
  let S' : ShortComplex (CochainComplex C' ℤ) :=
    ShortComplex.mk _ _ (T.stepIncl_stepProj Φ r r' h)
  have hE := shortExact_pushRow (S := S') (T.shortExact_step Φ r r' h) t
  have := (Φ.exactX _ (T.shortExact r r' h)).epi_g
  have hlift : Φ.GX.map (T.incl r r' h) ≫ T.stepRight Φ r ≫ pushout.inr t S'.f = 0 := by
    rw [← T.stepRight_stepIncl_assoc Φ r r' h]
    erw [← pushout.condition]
    simp [t]
  obtain ⟨θ, hθ⟩ : ∃ θ, Φ.GX.map (T.proj r) ≫ θ = T.stepRight Φ r ≫ pushout.inr t S'.f :=
    ⟨_, (Φ.exactX _ (T.shortExact r r' h)).exact.g_desc _ hlift⟩
  have h₁₂ : 𝟙 _ ≫ pushout.inl t S'.f = Φ.a.app (T.gr r) ≫ θ := by
    have : Epi (Φ.G₁.map (T.proj r)) := (Φ.exact₁ _ (T.shortExact r r' h)).epi_g
    have hn := Φ.a.naturality (T.proj r)
    rw [id_comp, ← cancel_epi (Φ.G₁.map (T.proj r)), reassoc_of% hn, hθ,
      ← T.step_condition_assoc Φ]
    have hc : T.incl (r - 1) r (sub_add_cancel r 1) =
        eqToHom (congrArg T.F hr.symm) ≫ T.incl (r - 1) (r' - 1) (by omega) := by
      subst hr; simp
    have hp : T.proj r = eqToHom (congrArg T.F hr.symm) ≫ T.proj (r' - 1) ≫
        eqToHom (congrArg T.gr hr) := by
      subst hr; simp
    rw [hc, Functor.map_comp, assoc, ← T.stepLeft_stepIncl_assoc Φ r r' h]
    erw [← pushout.condition]
    simp only [t]
    simp only [assoc, stepLeft_stepProj_assoc, biprod.inl_fst_assoc, ← Functor.map_comp_assoc,
      ← hp]
    rfl
  have : Epi (Φ.GX.map (T.proj r)) := (Φ.exactX _ (T.shortExact r r' h)).epi_g
  have h₂₃ : θ ≫ (pushRow S' t).g = Φ.b.app (T.gr r) ≫ biprod.inr := by
    rw [← cancel_epi (Φ.GX.map (T.proj r)), reassoc_of% hθ]
    erw [pushout.inr_desc]
    exact T.stepRight_stepProj Φ r
  have hn := triangleOfSESδ_naturality (Φ.shortExact (T.gr r)) hE
    { τ₁ := 𝟙 _, τ₂ := θ, τ₃ := biprod.inr, comm₁₂ := h₁₂, comm₂₃ := h₂₃ }
  have hp' := triangleOfSESδ_naturality (T.shortExact_step Φ r r' h) hE (toPushRow S' t)
  have e : (Q.map (T.stepProj Φ r'))⟦(1 : ℤ)⟧' ≫
      (Q.map ((biprod.fst : T.stepGr Φ r' ⟶ _) ≫ Φ.G₁.map (eqToHom (congrArg T.gr hr))))⟦(1 : ℤ)⟧' =
      (Q.map t)⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Q.map_comp]
  refine (congrArg (Q.map _ ≫ ·) ((assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans hp'))).trans ?_
  refine Eq.trans (congrArg (Q.map _ ≫ ·) ?_) (hn.symm.trans ?_)
  · exact (congrArg (· ≫ _) (Q.map_id _)).trans (id_comp _)
  · exact (congrArg (_ ≫ ·) ((congrArg _ (Q.map_id _)).trans
      ((shiftFunctor (DerivedCategory C') (1 : ℤ)).map_id _))).trans (comp_id _)

end Components

end SplitTower

end FloerLinks

end
