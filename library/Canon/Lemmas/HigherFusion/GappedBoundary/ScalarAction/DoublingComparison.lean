/-
Scalars compared through a functor that loses the ends of morphisms.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Tactic.Abel

/-!
# Scalars compared through a forgetful functor

A functor `Λ : K ⥤ F` out of a linear category is thought of as forgetting the ends of morphisms:
it need not be faithful, nor linear, and isomorphisms of `F` need not come from `K`. All that is
asked is that morphisms of `F` conjugate to images by isomorphisms that already match one pair of
images are images, and that only zero morphisms have the image of zero. Two diagrams in `K` with
naturally isomorphic images are then compared: where both give a point `j` of the index category
a double `j ⊕ j`, endomorphisms of `j` that the first diagram does not distinguish are not
distinguished by the second, when one of them is a scalar there. The double is what excludes
twists of the scalars, as a morphism `diag(r, 1)` remembers the ratio `r`.

* `HigherFusion.LiftsConjugates`, `HigherFusion.DetectsZero`: the two properties.
* `HigherFusion.eq_smul_of_doublings`: the comparison.
-/

open CategoryTheory

namespace HigherFusion

universe v v' v'' u u' u''

variable {K : Type u} [Category.{v} K] {F : Type u'} [Category.{v'} F]

/-- Morphisms conjugate to images by isomorphisms that match one pair of images are images. -/
def LiftsConjugates (Λ : K ⥤ F) : Prop :=
  ∀ ⦃p p' q q' : K⦄ (a : Λ.obj p ≅ Λ.obj q) (a' : Λ.obj p' ≅ Λ.obj q') (x₀ : p ⟶ p')
    (y₀ : q ⟶ q'), Λ.map x₀ ≫ a'.hom = a.hom ≫ Λ.map y₀ →
      ∀ y : q ⟶ q', ∃ x : p ⟶ p', Λ.map x = a.hom ≫ Λ.map y ≫ a'.inv

/-- Only zero morphisms have the image of a zero morphism. -/
def DetectsZero [Limits.HasZeroMorphisms K] (Λ : K ⥤ F) : Prop :=
  ∀ ⦃p q : K⦄ (f : p ⟶ q), Λ.map f = Λ.map 0 → f = 0

variable {J : Type u''} [Category.{v''} J]

/-- A double of an endomorphism `e` of `j`: an object with two split inclusions of `j` that are
orthogonal up to an endomorphism `o` and an endomorphism that is `e` on the first and the
identity on the second. -/
structure Doubling {j : J} (o e : j ⟶ j) where
  /-- The double. -/
  double : J
  /-- The first inclusion. -/
  inl : j ⟶ double
  /-- The second inclusion. -/
  inr : j ⟶ double
  /-- The first projection. -/
  fst : double ⟶ j
  /-- The second projection. -/
  snd : double ⟶ j
  /-- The endomorphism. -/
  diag : double ⟶ double
  inl_fst : inl ≫ fst = 𝟙 j
  inr_snd : inr ≫ snd = 𝟙 j
  inl_snd : inl ≫ snd = o
  inr_fst : inr ≫ fst = o
  inl_diag : inl ≫ diag = e ≫ inl
  inr_diag : inr ≫ diag = inr

variable [Preadditive K] {Λ : K ⥤ F}

section Compare

variable (hlift : LiftsConjugates Λ) (hzero : DetectsZero Λ) {G Φ : J ⥤ K}
  (χ : G ⋙ Λ ≅ Φ ⋙ Λ)

include hlift in
/-- Isomorphisms of images in a diagram carry zero morphisms to zero morphisms. -/
theorem map_zero_of_natIso {a b : J} (s : a ⟶ b) :
    Λ.map (0 : G.obj a ⟶ G.obj b) ≫ (χ.app b).hom =
      (χ.app a).hom ≫ Λ.map (0 : Φ.obj a ⟶ Φ.obj b) := by
  obtain ⟨x, hx⟩ := hlift (χ.app a) (χ.app b) (G.map s) (Φ.map s) (χ.hom.naturality s) 0
  obtain ⟨g, hg⟩ := hlift (χ.app a).symm (χ.app a).symm (Φ.map (𝟙 a)) (G.map (𝟙 a))
    (by simp) 0
  -- `x` is the image of zero; composed with a further zero it is zero
  have h : Λ.map (0 : G.obj a ⟶ G.obj b) = Λ.map x := by
    have e : Λ.map (0 : G.obj a ⟶ G.obj a) = (χ.app a).hom ≫ Λ.map g ≫ (χ.app a).inv := by
      rw [hg]
      simp
    calc Λ.map (0 : G.obj a ⟶ G.obj b)
      _ = Λ.map (0 : G.obj a ⟶ G.obj a) ≫ Λ.map x := by
        rw [← Λ.map_comp, Limits.zero_comp]
      _ = (χ.app a).hom ≫ Λ.map (g ≫ 0) ≫ (χ.app b).inv := by
        rw [e, hx, Λ.map_comp]
        simp
      _ = Λ.map x := by rw [Limits.comp_zero, hx]
  rw [h, hx]
  simp

include hlift hzero χ in
/-- What the second diagram sends to zero the first does. -/
theorem map_eq_zero_of_natIso {a b : J} (s : a ⟶ b) (h : Φ.map s = 0) : G.map s = 0 := by
  refine hzero _ ((cancel_mono (χ.app b).hom).1 ?_)
  rw [map_zero_of_natIso hlift χ s, ← h]
  exact χ.hom.naturality s

include hlift hzero χ in
/-- A decomposition of the identity of the double by the second diagram is one by the first. -/
theorem total_of_natIso {j : J} {o e : j ⟶ j} (ho : Φ.map o = 0) (d : Doubling o e)
    (hd : Φ.map (d.fst ≫ d.inl) + Φ.map (d.snd ≫ d.inr) = 𝟙 _) :
    G.map (d.fst ≫ d.inl) + G.map (d.snd ≫ d.inr) = 𝟙 _ := by
  have hGo := map_eq_zero_of_natIso hlift hzero χ o ho
  have h11 : G.map d.inl ≫ G.map d.fst = 𝟙 _ := by rw [← G.map_comp, d.inl_fst, G.map_id]
  have h22 : G.map d.inr ≫ G.map d.snd = 𝟙 _ := by rw [← G.map_comp, d.inr_snd, G.map_id]
  have h12 : G.map d.inl ≫ G.map d.snd = 0 := by rw [← G.map_comp, d.inl_snd, hGo]
  have h21 : G.map d.inr ≫ G.map d.fst = 0 := by rw [← G.map_comp, d.inr_fst, hGo]
  set x := 𝟙 (G.obj d.double) - (G.map (d.fst ≫ d.inl) + G.map (d.snd ≫ d.inr)) with hxdef
  have hl : G.map d.inl ≫ x = 0 := by
    simp [hxdef, Preadditive.comp_sub, Preadditive.comp_add, G.map_comp, reassoc_of% h11,
      reassoc_of% h12]
  have hr : G.map d.inr ≫ x = 0 := by
    simp [hxdef, Preadditive.comp_sub, Preadditive.comp_add, G.map_comp, reassoc_of% h22,
      reassoc_of% h21]
  obtain ⟨y, hy⟩ := hlift (χ.app d.double).symm (χ.app d.double).symm (Φ.map (𝟙 _))
    (G.map (𝟙 _)) (by simp) x
  have key : ∀ i : j ⟶ d.double, G.map i ≫ x = 0 → Φ.map i ≫ y = 0 := fun i hi => by
    refine hzero _ ((cancel_epi (χ.app j).hom).1 ?_)
    have hn : (χ.app j).hom ≫ Λ.map (Φ.map i) = Λ.map (G.map i) ≫ (χ.app d.double).hom :=
      (χ.hom.naturality i).symm
    rw [Λ.map_comp, ← map_zero_of_natIso hlift χ i, ← hi, Λ.map_comp, Category.assoc,
      reassoc_of% hn, hy]
    simp
  have hy0 : y = 0 := by
    rw [← Category.id_comp y, ← hd, Preadditive.add_comp, Φ.map_comp, Φ.map_comp, Category.assoc,
      Category.assoc, key _ hl, key _ hr]
    simp
  have hx0 : x = 0 := by
    refine hzero _ ((cancel_mono (χ.app d.double).hom).1 ?_)
    rw [map_zero_of_natIso hlift χ (𝟙 _), ← hy0, hy]
    simp
  rw [hxdef, sub_eq_zero] at hx0
  exact hx0.symm

variable {k : Type*} [Semiring k] [Linear k K]

include hlift hzero χ in
/-- Endomorphisms of a point that the first diagram does not distinguish and that have doubles
are sent by the second diagram to the same multiple of the identity, if one is. -/
theorem eq_smul_of_doublings {j : J} {o o' e e' : j ⟶ j} (ho : Φ.map o = 0)
    (ho' : Φ.map o' = 0) (d : Doubling o e)
    (hd : Φ.map (d.fst ≫ d.inl) + Φ.map (d.snd ≫ d.inr) = 𝟙 _) (d' : Doubling o' e')
    (hd' : Φ.map (d'.fst ≫ d'.inl) + Φ.map (d'.snd ≫ d'.inr) = 𝟙 _) (he : G.map e = G.map e')
    (r : k) (hr : Φ.map e = r • 𝟙 _) : Φ.map e' = r • 𝟙 _ := by
  have hGo := map_eq_zero_of_natIso hlift hzero χ o ho
  have hG := total_of_natIso hlift hzero χ ho d hd
  -- the comparison of the doubles in the first diagram
  let T := G.map (d.fst ≫ d'.inl) + G.map (d.snd ≫ d'.inr)
  have hTl : G.map d.inl ≫ T = G.map d'.inl := by
    simp only [T, Preadditive.comp_add, ← G.map_comp, reassoc_of% d.inl_fst,
      reassoc_of% d.inl_snd]
    simp only [G.map_comp, hGo, Limits.zero_comp, add_zero]
  have hTr : G.map d.inr ≫ T = G.map d'.inr := by
    simp only [T, Preadditive.comp_add, ← G.map_comp, reassoc_of% d.inr_fst,
      reassoc_of% d.inr_snd]
    simp only [G.map_comp, hGo, Limits.zero_comp, zero_add]
  have hcomm : G.map d.diag ≫ T = T ≫ G.map d'.diag := by
    rw [← Category.id_comp (G.map d.diag ≫ T), ← Category.id_comp (T ≫ G.map d'.diag), ← hG]
    simp only [Preadditive.add_comp, G.map_comp, Category.assoc, reassoc_of% hTl,
      reassoc_of% hTr]
    simp only [← G.map_comp_assoc, d.inl_diag, d.inr_diag]
    simp only [G.map_comp, Category.assoc, hTl, hTr, he]
    simp only [← G.map_comp, d'.inl_diag, d'.inr_diag]
  -- and in the second
  obtain ⟨w, hw⟩ := hlift (χ.app d.double).symm (χ.app d'.double).symm
    (Φ.map (d.fst ≫ d'.inl)) (G.map (d.fst ≫ d'.inl))
    (by simpa using (χ.inv.naturality (d.fst ≫ d'.inl))) T
  have hwn : (χ.app d.double).hom ≫ Λ.map w = Λ.map T ≫ (χ.app d'.double).hom := by
    rw [hw]
    simp
  have hwD : Λ.map (Φ.map d.diag ≫ w) = Λ.map (w ≫ Φ.map d'.diag) := by
    have n₁ : Λ.map (G.map d.diag) ≫ (χ.app d.double).hom =
        (χ.app d.double).hom ≫ Λ.map (Φ.map d.diag) := χ.hom.naturality d.diag
    have n₂ : Λ.map (G.map d'.diag) ≫ (χ.app d'.double).hom =
        (χ.app d'.double).hom ≫ Λ.map (Φ.map d'.diag) := χ.hom.naturality d'.diag
    rw [← cancel_epi (χ.app d.double).hom, Λ.map_comp, Λ.map_comp, reassoc_of% n₁.symm, hwn,
      reassoc_of% hwn, ← n₂, ← Λ.map_comp_assoc, ← Λ.map_comp_assoc, hcomm]
  -- the entries of the comparison
  have entry : ∀ (i : j ⟶ d.double) (i' : j ⟶ d'.double) (q : d'.double ⟶ j),
      G.map i ≫ T = G.map i' →
        Λ.map (Φ.map i ≫ w ≫ Φ.map q) = Λ.map (Φ.map (i' ≫ q)) := fun i i' q hi => by
    have n₁ : Λ.map (G.map i) ≫ (χ.app d.double).hom = (χ.app j).hom ≫ Λ.map (Φ.map i) :=
      χ.hom.naturality i
    have n₂ : Λ.map (G.map i') ≫ (χ.app d'.double).hom = (χ.app j).hom ≫ Λ.map (Φ.map i') :=
      χ.hom.naturality i'
    rw [← cancel_epi (χ.app j).hom, Φ.map_comp, Λ.map_comp, Λ.map_comp, Λ.map_comp,
      reassoc_of% n₁.symm, reassoc_of% hwn, ← Λ.map_comp_assoc, hi, reassoc_of% n₂]
  set α₁ := Φ.map d.inl ≫ w ≫ Φ.map d'.fst
  set α₂ := Φ.map d.inr ≫ w ≫ Φ.map d'.snd
  have h₁ : Λ.map α₁ = Λ.map (𝟙 _) := by
    rw [entry _ _ _ hTl, d'.inl_fst, Φ.map_id]
  have h₂ : Λ.map α₂ = Λ.map (𝟙 _) := by
    rw [entry _ _ _ hTr, d'.inr_snd, Φ.map_id]
  have h₁₂ : Φ.map d.inl ≫ w ≫ Φ.map d'.snd = 0 :=
    hzero _ (by rw [entry _ _ _ hTl, d'.inl_snd, ho'])
  have h₂₁ : Φ.map d.inr ≫ w ≫ Φ.map d'.fst = 0 :=
    hzero _ (by rw [entry _ _ _ hTr, d'.inr_fst, ho'])
  have hDl : Φ.map d.inl ≫ Φ.map d.diag = r • Φ.map d.inl := by
    rw [← Φ.map_comp, d.inl_diag, Φ.map_comp, hr, Linear.smul_comp, Category.id_comp]
  have hDr : Φ.map d.inr ≫ Φ.map d.diag = Φ.map d.inr := by rw [← Φ.map_comp, d.inr_diag]
  have hfst : Φ.map d'.diag ≫ Φ.map d'.fst = Φ.map d'.fst ≫ Φ.map e' := by
    rw [← Category.id_comp (Φ.map d'.diag ≫ Φ.map d'.fst), ← hd']
    simp only [Preadditive.add_comp, Φ.map_comp, Category.assoc]
    simp only [← Φ.map_comp, reassoc_of% d'.inl_diag, reassoc_of% d'.inr_diag, d'.inl_fst,
      d'.inr_fst]
    simp [Φ.map_comp, ho']
  have hsnd : Φ.map d'.diag ≫ Φ.map d'.snd = Φ.map d'.snd := by
    rw [← Category.id_comp (Φ.map d'.diag ≫ Φ.map d'.snd), ← hd']
    simp only [Preadditive.add_comp, Φ.map_comp, Category.assoc]
    simp only [← Φ.map_comp, reassoc_of% d'.inl_diag, reassoc_of% d'.inr_diag, d'.inl_snd,
      d'.inr_snd]
    simp [Φ.map_comp, ho']
  -- a column and a row which the first double sends to zero
  let c := α₂ ≫ Φ.map d.inl + Φ.map d.inr
  let l := Φ.map d'.fst - Φ.map d'.snd ≫ (r • α₁)
  have hA : c ≫ Φ.map d.diag ≫ w ≫ l = 0 := by
    simp only [c, l, Preadditive.add_comp, Category.assoc, reassoc_of% hDl, reassoc_of% hDr,
      Linear.smul_comp, Linear.comp_smul, Preadditive.comp_sub, reassoc_of% h₁₂,
      h₂₁]
    simp only [α₁, α₂, Category.assoc, Limits.zero_comp, Limits.comp_zero, smul_zero]
    abel_nf
  have hB : c ≫ w ≫ Φ.map d'.diag ≫ l = α₂ ≫ α₁ ≫ (Φ.map e' - r • 𝟙 _) := by
    simp only [c, l, Preadditive.add_comp, Category.assoc, Preadditive.comp_sub, hfst,
      reassoc_of% hsnd, reassoc_of% h₁₂, reassoc_of% h₂₁]
    simp only [α₁, α₂, Category.assoc, Linear.comp_smul, Category.comp_id, Limits.zero_comp,
      Limits.comp_zero, smul_zero]
    abel
  have h0 : Λ.map (α₂ ≫ α₁ ≫ (Φ.map e' - r • 𝟙 _)) = Λ.map 0 := by
    rw [← hA, ← hB]
    simp only [Λ.map_comp]
    rw [← Λ.map_comp_assoc (Φ.map d.diag), hwD, Λ.map_comp_assoc]
  rw [Λ.map_comp α₂, Λ.map_comp α₁, h₁, h₂, Λ.map_id, Category.id_comp, Category.id_comp] at h0
  exact sub_eq_zero.1 (hzero _ h0)

end Compare

end HigherFusion
