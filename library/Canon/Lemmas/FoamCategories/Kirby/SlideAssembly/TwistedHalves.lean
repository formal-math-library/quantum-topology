/-
Slides over several parallels exchange the halves of the Kirby colour by their parity.
-/
import Canon.Lemmas.FoamCategories.Kirby.DottedTLVanishing
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.KirbyHalves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.StrideStages
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Slides over several parallels, naturally in the other colours

When the component slid has `w` parallels, a slide takes the stage with `n` strands to that with
`n + w`, so the half `ω_p` goes to `ω_(p+w)`, and `w` changes with the colours of the other
components.  Maps of tuples keep all parities or vanish, so the halves with a varying index form
functors.  If at each tuple the slides commute with the steps, the slides back invert them up to
units and each stage factors through one, and the slides commute with the generators up to scalars,
those of dots depending on the place and the numbers of strands alone, then the extensions with
`ω` are naturally isomorphic.

## Main definitions

* `FoamCat.indexTwist`: functors chosen by an index that maps between nonzero values keep.
* `FoamCat.ParallelSlides`: the data of slides over several parallels.

## Main results

* `FoamCat.ParallelSlides.nonempty_iso_kirbyColour`: the isomorphism.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

namespace FoamCat

section IndexTwist

variable {J : Type*} [Category J] {E : Type*} [Category E] [HasZeroMorphisms E]
  (B : ℕ → J ⥤ E) (π : J → ℕ)
  (hπ : ∀ {X Y : J} (f : X ⟶ Y), π X ≠ π Y → ∀ q, (B q).map f = 0)

/-- The functors `B q` with `q` the index `π` of the variable: maps between different indices act
by zero. -/
def indexTwist : J ⥤ E where
  obj X := (B (π X)).obj X
  map {X Y} f :=
    if h : π X = π Y then (B (π X)).map f ≫ eqToHom (by rw [h]) else 0
  map_id X := by simp
  map_comp {X Y Z} f g := by
    by_cases h₁ : π X = π Y
    · by_cases h₂ : π Y = π Z
      · have key : ∀ q (e₁ : π X = q) (e₂ : q = π Z),
            (B (π X)).map (f ≫ g) ≫ eqToHom (by rw [e₁, e₂]) =
              ((B (π X)).map f ≫ eqToHom (show (B (π X)).obj Y = (B q).obj Y by rw [e₁])) ≫
                (B q).map g ≫ eqToHom (show (B q).obj Z = (B (π Z)).obj Z by rw [e₂]) := by
          rintro q rfl e₂
          simp
        rw [dif_pos (h₁.trans h₂), dif_pos h₁, dif_pos h₂]
        exact key _ h₁ h₂
      · rw [dif_neg (fun h => h₂ (h₁.symm.trans h)), dif_neg h₂, comp_zero]
    · rw [dif_neg h₁, zero_comp]
      by_cases h₃ : π X = π Z
      · rw [dif_pos h₃, Functor.map_comp, hπ f h₁, zero_comp, zero_comp]
      · rw [dif_neg h₃]

end IndexTwist

/-- Two colimit cofans with summands isomorphic in either order. -/
theorem exists_iso_of_cofans {E : Type*} [Category E] {A A' X : E} {inl : A ⟶ X} {inr : A' ⟶ X}
    (hs : IsColimit (BinaryCofan.mk inl inr)) {C : ℕ → E} {X' : E} {j : ∀ q, C q ⟶ X'}
    (hs' : IsColimit (BinaryCofan.mk (j 0) (j 1))) {a b : ℕ}
    (hab : a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) (e₀ : A ≅ C a) (e₁ : A' ≅ C b) :
    ∃ φ : X ≅ X', inl ≫ φ.hom = e₀.hom ≫ j a ∧ inr ≫ φ.hom = e₁.hom ≫ j b := by
  obtain ⟨key⟩ : Nonempty (IsColimit (BinaryCofan.mk (e₀.hom ≫ j a) (e₁.hom ≫ j b))) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨BinaryCofan.isColimitCompRightIso (BinaryCofan.mk (e₀.hom ≫ j 0) (j 1)) e₁.hom
        (BinaryCofan.isColimitCompLeftIso (BinaryCofan.mk (j 0) (j 1)) e₀.hom hs')⟩
    · exact ⟨BinaryCofan.isColimitCompRightIso (BinaryCofan.mk (e₀.hom ≫ j 1) (j 0)) e₁.hom
        (BinaryCofan.isColimitCompLeftIso (BinaryCofan.mk (j 1) (j 0)) e₀.hom
          (BinaryCofan.isColimitFlip hs'))⟩
  exact ⟨hs.coconePointUniqueUpToIso key, hs.comp_coconePointUniqueUpToIso_hom key ⟨.left⟩,
    hs.comp_coconePointUniqueUpToIso_hom key ⟨.right⟩⟩

namespace ShiftedDottedTL

open PresentedBicategory

variable {k : Type} [CommRing k]

/-- The number of strands of a shifted tensor power. -/
abbrev strandCount (X : ShiftedDottedTL k) : ℕ := X.1.1.length

/-- A shifted `n`-th power has `n` strands. -/
@[simp]
theorem strandCount_obj (t : ℤ) (n : ℕ) : strandCount (obj k t n) = n := by
  simp [strandCount, DottedTL.obj, DottedTL.word, homMk]

/-- A map between powers of different parity vanishes. -/
theorem eq_zero_of_strandCount {X Y : ShiftedDottedTL k}
    (h : strandCount X % 2 ≠ strandCount Y % 2) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨t, n, rfl⟩ := exists_eq_obj X
  obtain ⟨s, m, rfl⟩ := exists_eq_obj Y
  rw [strandCount_obj, strandCount_obj] at h
  exact eq_zero_of_parity h f

end ShiftedDottedTL

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {i : Fin (n + 1)} {D : Type 1}
  [Category.{0} D] [Preadditive D] [Linear k D] [HasFiniteBiproducts D]
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D}
  {Ψ Ψ' : (Fin (n + 1) → AnnularColour k) ⥤ Ind D}

/-- The index of the half after a slide of `ω_p`. -/
def slidIndex (w : (Fin n → ℕ) → ℕ) (p : ℕ) (X : Fin n → ShiftedDottedTL k) : ℕ :=
  (p + w fun l => strandCount (X l)) % 2

omit [CharZero k] in
/-- The index is `0` or `1`. -/
theorem slidIndex_lt (w : (Fin n → ℕ) → ℕ) (p : ℕ) (X : Fin n → ShiftedDottedTL k) :
    slidIndex w p X < 2 :=
  Nat.mod_lt _ two_pos

omit [CharZero k] [HasFiniteBiproducts D] in
/-- A map of tuples that changes the index of the slid half acts by zero. -/
theorem LinearInEach.map_eq_zero_of_slidIndex {F : (Fin n → ShiftedDottedTL k) ⥤ Ind D}
    (hF : LinearInEach F) {w : (Fin n → ℕ) → ℕ}
    (hw : ∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2) (p : ℕ)
    {X Y : Fin n → ShiftedDottedTL k} (f : X ⟶ Y) (h : slidIndex w p X ≠ slidIndex w p Y) :
    F.map f = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, strandCount (X l) % 2 ≠ strandCount (Y l) % 2 := by
    by_contra! hc
    exact h (by simp only [slidIndex, Nat.add_mod p, hw _ _ hc])
  exact (additiveInEach_of_lines fun j Y => (hF j Y).1).map_eq_zero f l
    (eq_zero_of_strandCount hl _)

/-- The functor of the other tuples at a half of the Kirby colour. -/
abbrev otherHalf (i : Fin (n + 1)) (Ψ : (Fin (n + 1) → AnnularColour k) ⥤ Ind D) (q : ℕ) :
    (Fin n → ShiftedDottedTL k) ⥤ Ind D :=
  otherPlaces (ShiftedDottedTL k) i ⋙ (insertColour i Ψ).obj (kirbyColourPart k q)

/-- The map from the stage of `m` strands at a tuple of the others. -/
abbrev otherStage (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) {q : ℕ} (hq : q < 2) (t : Fin n → ℤ)
    (μ : Fin n → ℕ) (m : ℕ) (hm : m % 2 = q % 2) :=
  strandStage (insertColourRestriction i (Classical.choice hΨ.restriction)) hq
    ((otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t μ)) m hm

omit [CharZero k] in
/-- The index at shifted tensor powers. -/
theorem slidIndex_powerTuple (w : (Fin n → ℕ) → ℕ) (p : ℕ) (t : Fin n → ℤ) (μ : Fin n → ℕ) :
    slidIndex w p (powerTuple k t μ) = (p + w μ) % 2 := by
  simp only [slidIndex, powerTuple, strandCount_obj]

/-- Slides over `w` parallels at the tuples of powers of the other components: maps between the
stages that commute with the steps and the generators, and slides back that invert them up to
units and through which every stage factors, on the halves of `ω`. -/
structure ParallelSlides (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ')
    (i : Fin (n + 1)) (w : (Fin n → ℕ) → ℕ) where
  /-- The slide at a tuple of the others and a stage. -/
  fwd : ∀ t μ m,
    ((insertPowers i Φ).obj (strandPower k m)).obj ((otherPlaces _ i).obj (powerTuple k t μ)) ⟶
    ((insertPowers i Φ').obj (strandPower k (m + w μ))).obj
      ((otherPlaces _ i).obj (powerTuple k t μ))
  /-- The slide back. -/
  bwd : ∀ t μ m,
    ((insertPowers i Φ').obj (strandPower k m)).obj ((otherPlaces _ i).obj (powerTuple k t μ)) ⟶
    ((insertPowers i Φ).obj (strandPower k (m + w μ))).obj
      ((otherPlaces _ i).obj (powerTuple k t μ))
  /-- The scalar of a dot at the other places, for each parity of the stage. -/
  δ : ℕ → Fin n → (Fin n → ℕ) → kˣ
  /-- The slide commutes with the steps. -/
  hfwd : ∀ t μ m q (hq : q < 2) (hm : (m + w μ) % 2 = q % 2),
    Ind.yoneda.map (((insertPowers i Φ).map (strandStep k m)).app _ ≫ fwd t μ (m + 2)) ≫
        otherStage (i := i) hΨ' hq t μ (m + 2 + w μ) (by omega) =
      Ind.yoneda.map (fwd t μ m) ≫ otherStage (i := i) hΨ' hq t μ (m + w μ) hm
  /-- The slide back commutes with the steps up to units. -/
  hbwd : ∀ t μ m q (hq : q < 2) (hm : (m + w μ) % 2 = q % 2), ∃ a : kˣ,
    Ind.yoneda.map (((insertPowers i Φ').map (strandStep k m)).app _ ≫ bwd t μ (m + 2)) ≫
        otherStage (i := i) hΨ hq t μ (m + 2 + w μ) (by omega) =
      (a : k) • (Ind.yoneda.map (bwd t μ m) ≫ otherStage (i := i) hΨ hq t μ (m + w μ) hm)
  /-- A slide back and the slide are a unit multiple of the transition map. -/
  hbf : ∀ t μ m q (hq : q < 2) (hm : m % 2 = q % 2), ∃ a : kˣ,
    Ind.yoneda.map (bwd t μ m ≫ fwd t μ (m + w μ)) ≫
        otherStage (i := i) hΨ' hq t μ (m + w μ + w μ) (by omega) =
      (a : k) • otherStage (i := i) hΨ' hq t μ m hm
  /-- Each stage of the source factors, on the colimit, through a slide back. -/
  hfac : ∀ t μ m q (hq : q < 2) (hm : m % 2 = q % 2),
    ∃ (l : ℕ) (hl : (l + w μ) % 2 = q % 2)
      (s : ((insertPowers i Φ).obj (strandPower k m)).obj
          ((otherPlaces _ i).obj (powerTuple k t μ)) ⟶
        ((insertPowers i Φ').obj (strandPower k l)).obj
          ((otherPlaces _ i).obj (powerTuple k t μ))),
    Ind.yoneda.map (s ≫ bwd t μ l) ≫ otherStage (i := i) hΨ hq t μ (l + w μ) hl =
      otherStage (i := i) hΨ hq t μ m hm
  /-- The slide commutes with the generators at the other places up to units. -/
  hgen : ∀ (g : DottedTLGen) (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : Fin n) (a b : ℕ)
    (hn : a + g.dom + b = μ j) (m q : ℕ) (hq : q < 2)
    (hm : (m + w (Function.update μ j (a + g.cod + b))) % 2 = q % 2)
    (hm' : (m + w μ) % 2 = q % 2), ∃ c : kˣ, (g = .dot → c = δ (m % 2) j μ) ∧
    Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k m)).map
        ((otherPlaces _ i).map (tupleGen g t μ j a b hn)) ≫ fwd _ _ m) ≫
        otherStage (i := i) hΨ' hq _ _ (m + w (Function.update μ j (a + g.cod + b))) hm =
      (c : k) • (Ind.yoneda.map (fwd t μ m ≫ ((insertPowers i Φ').obj (strandPower k (m + w μ))).map
        ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫
          otherStage (i := i) hΨ' hq _ _ (m + w μ) hm')

variable {hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ} {hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ'} {w : (Fin n → ℕ) → ℕ}

/-- The functor of the other tuples at the half to which `ω_p` is slid. -/
abbrev slidHalf (hΦ' : LinearInEach Φ') (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ') (i : Fin (n + 1))
    (w : (Fin n → ℕ) → ℕ) (hw : ∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2)
    (p : ℕ) : (Fin n → ShiftedDottedTL k) ⥤ Ind D :=
  indexTwist (otherHalf i Ψ') (slidIndex w p) fun f h q =>
    have := hasFiniteCoproducts_of_hasFiniteBiproducts D
    (linearInEach_kirbyHalf hΦ' hΨ' q).map_eq_zero_of_slidIndex hw p f h

/-- A map between equal indices acts as at that half. -/
theorem slidHalf_map (hΦ' : LinearInEach Φ') (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ')
    (hw : ∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2) (p : ℕ)
    {X Y : Fin n → ShiftedDottedTL k} (f : X ⟶ Y) (h : slidIndex w p X = slidIndex w p Y) :
    (slidHalf hΦ' hΨ' i w hw p).map f = (otherHalf i Ψ' (slidIndex w p X)).map f ≫
      eqToHom (congrArg (fun q => (otherHalf i Ψ' q).obj Y) h) :=
  dif_pos h

/-- A map between different indices acts by zero. -/
theorem slidHalf_map_of_ne (hΦ' : LinearInEach Φ') (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ')
    (hw : ∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2) (p : ℕ)
    {X Y : Fin n → ShiftedDottedTL k} (f : X ⟶ Y) (h : slidIndex w p X ≠ slidIndex w p Y) :
    (slidHalf hΦ' hΨ' i w hw p).map f = 0 :=
  dif_neg h

/-- At the slid half the extension is linear in each other place. -/
theorem linearInEach_slidHalf (hΦ' : LinearInEach Φ') (hΨ' : IsColourExtension (Φ' ⋙ Ind.yoneda) Ψ')
    (hw : ∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2) (p : ℕ) :
    LinearInEach (slidHalf hΦ' hΨ' i w hw p) := by
  intro l rest
  let L := Prod.sectR rest (ShiftedDottedTL k) ⋙ colourInsert l
  have hl := fun q => linearInEach_kirbyHalf (i := i) hΦ' hΨ' q l rest
  constructor
  · refine ⟨fun {x y f g} => ?_⟩
    have : (L ⋙ otherHalf i Ψ' (slidIndex w p (L.obj x))).Additive :=
      (hl (slidIndex w p (L.obj x))).1
    change (slidHalf hΦ' hΨ' i w hw p).map (L.map (f + g)) =
      (slidHalf hΦ' hΨ' i w hw p).map (L.map f) + (slidHalf hΦ' hΨ' i w hw p).map (L.map g)
    by_cases h : slidIndex w p (L.obj x) = slidIndex w p (L.obj y)
    · rw [slidHalf_map hΦ' hΨ' hw p _ h, slidHalf_map hΦ' hΨ' hw p _ h,
        slidHalf_map hΦ' hΨ' hw p _ h]
      exact (congrArg (· ≫ _) ((L ⋙ otherHalf i Ψ' _).map_add)).trans
        (Preadditive.add_comp _ _ _ _ _ _)
    · simp only [slidHalf_map_of_ne hΦ' hΨ' hw p _ h]
      exact (add_zero _).symm
  · refine ⟨fun {x y} f c => ?_⟩
    have : (L ⋙ otherHalf i Ψ' (slidIndex w p (L.obj x))).Additive :=
      (hl (slidIndex w p (L.obj x))).1
    have : (L ⋙ otherHalf i Ψ' (slidIndex w p (L.obj x))).Linear k :=
      (hl (slidIndex w p (L.obj x))).2
    change (slidHalf hΦ' hΨ' i w hw p).map (L.map (c • f)) =
      c • (slidHalf hΦ' hΨ' i w hw p).map (L.map f)
    by_cases h : slidIndex w p (L.obj x) = slidIndex w p (L.obj y)
    · rw [slidHalf_map hΦ' hΨ' hw p _ h, slidHalf_map hΦ' hΨ' hw p _ h]
      exact (congrArg (· ≫ _) ((L ⋙ otherHalf i Ψ' _).map_smul c f)).trans
        (Linear.smul_comp _ _ _ _ _ _)
    · simp only [slidHalf_map_of_ne hΦ' hΨ' hw p _ h]
      exact (smul_zero _).symm

omit [Preadditive D] [Linear k D] [HasFiniteBiproducts D] in
/-- Equal halves have equal stages. -/
theorem otherStage_comp_eqToHom {q q' : ℕ} (e : q = q') (hq : q < 2) (hq' : q' < 2)
    (t : Fin n → ℤ) (μ : Fin n → ℕ) (m : ℕ) (hm : m % 2 = q % 2) (hm' : m % 2 = q' % 2)
    (he : ((insertColour i Ψ').obj (kirbyColourPart k q)).obj
        ((otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t μ)) =
      ((insertColour i Ψ').obj (kirbyColourPart k q')).obj
        ((otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t μ))) :
    otherStage hΨ' hq t μ m hm ≫ eqToHom he = otherStage hΨ' hq' t μ m hm' := by
  subst e
  exact Category.comp_id _

omit [Preadditive D] [Linear k D] [HasFiniteBiproducts D] in
/-- The maps from the stages are natural in the other tuples. -/
theorem otherStage_comp_map (hΨ : IsColourExtension (Φ ⋙ Ind.yoneda) Ψ) {q : ℕ} (hq : q < 2) (g : DottedTLGen)
    (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : Fin n) (a b : ℕ) (hn : a + g.dom + b = μ j) (l : ℕ)
    (hl : l % 2 = q % 2) :
    otherStage (i := i) hΨ hq t μ l hl ≫ (otherHalf i Ψ q).map (tupleGen g t μ j a b hn) =
      Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k l)).map
          ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫
        otherStage hΨ hq _ _ l hl := by
  obtain ⟨s, rfl⟩ := exists_eq_add_two_mul hq hl
  simp only [otherStage, strandStage_eq]
  exact ((kirbyStage _ q s).naturality _).symm

namespace ParallelSlides

variable (S : ParallelSlides hΨ hΨ' i w) (hΦ : LinearInEach Φ) (hΦ' : LinearInEach Φ')
  (hw : ∀ μ μ' : Fin n → ℕ, (∀ l, μ l % 2 = μ' l % 2) → w μ % 2 = w μ' % 2)

include S hΦ in
/-- **A half is exchanged with the slid half.** -/
theorem nonempty_iso_half {p : ℕ} (hp : p < 2) :
    Nonempty (otherHalf i Ψ p ≅ slidHalf hΦ' hΨ' i w hw p) := by
  have := hasFiniteCoproducts_of_hasFiniteBiproducts D
  have := preservesColimitsOfShape_insertColour i hΨ ℕ
  have := preservesColimitsOfShape_insertColour i hΨ' ℕ
  let α := insertColourRestriction i (Classical.choice hΨ.restriction)
  let α' := insertColourRestriction i (Classical.choice hΨ'.restriction)
  have hyl := Indization.yoneda_linear (k := k) (A := D)
  have hadd : ∀ t μ, ∃ e : (otherHalf i Ψ p).obj (powerTuple k t μ) ≅
      (slidHalf hΦ' hΨ' i w hw p).obj (powerTuple k t μ), ∀ m hm,
        otherStage hΨ hp t μ m hm ≫ e.hom =
        Ind.yoneda.map (S.fwd t μ m) ≫ otherStage hΨ'
          (q := slidIndex w p (powerTuple k t μ)) (slidIndex_lt w p _) t μ (m + w μ)
          (by rw [slidIndex_powerTuple]; omega) := fun t μ => by
    have he := slidIndex_powerTuple (k := k) w p t μ
    refine (isStrideColimit_strandStage α hp _).exists_iso (k := k)
      (isStrideColimit_strandStage α' (slidIndex_lt w p (powerTuple k t μ)) _)
      (M := w μ) (by omega) (fun m => Ind.yoneda.map (S.fwd t μ m))
      (fun m => Ind.yoneda.map (S.bwd t μ m)) (fun m hm => ?_) (fun m hm => ?_)
      (fun m hm => ?_) fun m hm => ?_
    · exact (Functor.map_comp_assoc _ _ _ _).symm.trans (S.hfwd t μ m _ _ (by omega))
    · exact (S.hbwd t μ m p hp (by omega)).imp fun a ha =>
        (Functor.map_comp_assoc _ _ _ _).symm.trans ha
    · obtain ⟨a, ha⟩ := S.hbf t μ m _ (slidIndex_lt w p (powerTuple k t μ)) hm
      exact ⟨a, (Functor.map_comp_assoc _ _ _ _).symm.trans ha⟩
    · obtain ⟨l, hl, s, hs⟩ := S.hfac t μ m p hp hm
      exact ⟨l, hl, Ind.yoneda.map s, (Functor.map_comp_assoc _ _ _ _).symm.trans hs⟩
  choose e he using hadd
  have key : ∀ (g : DottedTLGen) (t : Fin n → ℤ) (μ : Fin n → ℕ) (j : Fin n) (a b : ℕ)
      (hn : a + g.dom + b = μ j),
      ∀ m hm, ∃ c : kˣ, (g = .dot → c = S.δ p j μ) ∧
        otherStage hΨ hp t μ m hm ≫ (otherHalf i Ψ p).map (tupleGen g t μ j a b hn) ≫
            (e _ _).hom =
          (c : k) • (otherStage hΨ hp t μ m hm ≫ (e t μ).hom ≫
            (slidHalf hΦ' hΨ' i w hw p).map (tupleGen g t μ j a b hn)) := by
    intro g t μ j a b hn m hm
    have hpar : ∀ l, Function.update μ j (a + g.cod + b) l % 2 = μ l % 2 := fun l => by
      rcases eq_or_ne l j with rfl | hl
      · rw [Function.update_self, ← hn]
        rcases g with ⟨⟨⟩⟩ | _ | _ <;> simp [DottedTLGen.dom, DottedTLGen.cod] <;> omega
      · rw [Function.update_of_ne hl]
    have e₁ := slidIndex_powerTuple (k := k) w p t μ
    have e₂ := slidIndex_powerTuple (k := k) w p (Function.update t j (t j - g.degree))
      (Function.update μ j (a + g.cod + b))
    have e₃ := hw _ _ hpar
    have hidx : slidIndex w p (powerTuple k t μ) = slidIndex w p
        (powerTuple k (Function.update t j (t j - g.degree))
          (Function.update μ j (a + g.cod + b))) := by omega
    obtain ⟨c, hcd, hc⟩ := S.hgen g t μ j a b hn m _ (slidIndex_lt w p
      (powerTuple k (Function.update t j (t j - g.degree))
        (Function.update μ j (a + g.cod + b)))) (by omega) (by omega)
    refine ⟨c, fun hg => by rw [hcd hg, show m % 2 = p by omega], ?_⟩
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (e _ _).hom) (otherStage_comp_map hΨ hp g t μ j a b hn m hm))).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (he _ _ m hm))).trans ?_
    refine (Functor.map_comp_assoc _ _ _ _).symm.trans (hc.trans (congrArg ((c : k) • ·) ?_))
    refine Eq.symm (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (he t μ m hm))).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (slidHalf_map hΦ' hΨ' hw p _ hidx)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (otherStage_comp_map hΨ' (slidIndex_lt w p (powerTuple k t μ)) g t μ j a b hn
            (m + w μ) (by omega))).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              (otherStage_comp_eqToHom hidx (slidIndex_lt w p _) (slidIndex_lt w p _)
                (Function.update t j (t j - g.degree)) (Function.update μ j (a + g.cod + b))
                (m + w μ) (by omega) (by omega) _)))))))).trans ?_
    exact (Functor.map_comp_assoc _ _ _ _).symm
  refine nonempty_iso_of_generators (linearInEach_kirbyHalf hΦ hΨ p)
    (linearInEach_slidHalf hΦ' hΨ' hw p) e
    (fun j μ => S.δ p j μ) (fun g t μ j a b hn _ => ?_) fun t μ j a b hn => ?_
  · exact (isStrideColimit_strandStage α hp _).exists_smul_eq (k := k) _ _
      fun m hm => (key g t μ j a b hn m hm).imp fun c h => h.2
  · refine (isStrideColimit_strandStage α hp _).hom_ext fun m hm => ?_
    obtain ⟨c, hcd, h⟩ := key .dot t μ j a b hn m hm
    rw [Linear.comp_smul, ← hcd rfl]
    exact h

include S hΦ hΦ' hw in
/-- **Slides over several parallels exchange `ω` with itself**, naturally in the other tensor
powers. -/
theorem nonempty_iso_kirbyColour :
    Nonempty ((insertColour i Ψ).obj (kirbyColour k) ≅
      (insertColour i Ψ').obj (kirbyColour k)) := by
  have := hasFiniteCoproducts_of_hasFiniteBiproducts D
  obtain ⟨f₀⟩ := S.nonempty_iso_half hΦ hΦ' hw (p := 0) two_pos
  obtain ⟨f₁⟩ := S.nonempty_iso_half hΦ hΦ' hw (p := 1) one_lt_two
  have := preservesBinaryCoproducts_insertColour i hΨ
  have := preservesBinaryCoproducts_insertColour i hΨ'
  let inj (q : ℕ) : kirbyColourPart k q ⟶ kirbyColour k :=
    if h : q = 0 then eqToHom (by rw [h]) ≫ coprod.inl
    else if h : q = 1 then eqToHom (by rw [h]) ≫ coprod.inr else 0
  have hcofan : ∀ (Θ : AnnularColour k ⥤ Ind D) [PreservesColimitsOfShape
      (Discrete WalkingPair) Θ],
      IsColimit (BinaryCofan.mk (Θ.map (inj 0)) (Θ.map (inj 1))) := fun Θ _ => by
    rw [show inj 0 = coprod.inl from (dif_pos rfl).trans (Category.id_comp _),
      show inj 1 = coprod.inr from
        ((dif_neg one_ne_zero).trans (dif_pos rfl)).trans (Category.id_comp _)]
    exact mapIsColimitOfPreservesOfIsColimit Θ _ _
      (coprodIsCoprod (kirbyColourPart k 0) (kirbyColourPart k 1))
  let Θ (X : Fin n → ShiftedDottedTL k) :=
    insertColour i Ψ ⋙ (evaluation _ _).obj ((otherPlaces _ i).obj X)
  let Θ' (X : Fin n → ShiftedDottedTL k) :=
    insertColour i Ψ' ⋙ (evaluation _ _).obj ((otherPlaces _ i).obj X)
  have main : ∀ X, ∃ φ : (Θ X).obj (kirbyColour k) ≅ (Θ' X).obj (kirbyColour k),
      (Θ X).map (inj 0) ≫ φ.hom = f₀.hom.app X ≫ (Θ' X).map (inj (slidIndex w 0 X)) ∧
      (Θ X).map (inj 1) ≫ φ.hom = f₁.hom.app X ≫ (Θ' X).map (inj (slidIndex w 1 X)) := fun X =>
    exists_iso_of_cofans (hcofan (Θ X)) (j := fun q => (Θ' X).map (inj q)) (hcofan (Θ' X))
      (by simp only [slidIndex]; omega) (f₀.app X) (f₁.app X)
  choose φ hφ₀ hφ₁ using main
  let G := otherPlaces (ShiftedDottedTL k) i ⋙ (insertColour i Ψ).obj (kirbyColour k)
  let G' := otherPlaces (ShiftedDottedTL k) i ⋙ (insertColour i Ψ').obj (kirbyColour k)
  have hinj : ∀ {X Y : Fin n → ShiftedDottedTL k} (F : (Fin (n + 1) → AnnularColour k) ⥤ Ind D)
      (g : X ⟶ Y) (q : ℕ),
      ((insertColour i F).obj (kirbyColourPart k q)).map ((otherPlaces _ i).map g) ≫
        ((insertColour i F).map (inj q)).app _ =
      ((insertColour i F).map (inj q)).app _ ≫
        ((insertColour i F).obj (kirbyColour k)).map ((otherPlaces _ i).map g) :=
    fun F g q => ((insertColour i F).map (inj q)).naturality _
  have side : ∀ (p : ℕ) (f : otherHalf i Ψ p ≅ slidHalf hΦ' hΨ' i w hw p),
      (∀ X, (Θ X).map (inj p) ≫ (φ X).hom =
        f.hom.app X ≫ (Θ' X).map (inj (slidIndex w p X))) →
      ∀ {X Y} (g : X ⟶ Y), (Θ X).map (inj p) ≫ G.map g ≫ (φ Y).hom =
        (Θ X).map (inj p) ≫ (φ X).hom ≫ G'.map g := fun p f hf X Y g => by
    erw [← reassoc_of% hinj Ψ g p, hf Y, reassoc_of% hf X, reassoc_of% f.hom.naturality g]
    erw [Category.assoc]
    refine congrArg (f.hom.app X ≫ ·) ?_
    by_cases h : slidIndex w p X = slidIndex w p Y
    · rw [slidHalf_map hΦ' hΨ' hw p g h]
      erw [← hinj Ψ' g]
      erw [Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      have cast : ∀ q (e : slidIndex w p X = q)
          (he : (otherHalf i Ψ' (slidIndex w p X)).obj Y = (otherHalf i Ψ' q).obj Y),
          eqToHom he ≫ (Θ' Y).map (inj q) = (Θ' Y).map (inj (slidIndex w p X)) := by
        rintro q rfl he
        exact Category.id_comp _
      exact cast _ h _
    · rw [slidHalf_map_of_ne hΦ' hΨ' hw p g h]
      erw [← hinj Ψ' g, (linearInEach_kirbyHalf hΦ' hΨ' _).map_eq_zero_of_slidIndex hw p g h]
      erw [zero_comp, zero_comp]
      rfl
  let ψ : G ≅ G' := NatIso.ofComponents φ fun {X Y} g =>
    BinaryCofan.IsColimit.hom_ext (hcofan (Θ X)) (side 0 f₀ hφ₀ g) (side 1 f₁ hφ₁ g)
  exact ⟨(Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (otherPlacesIso _ i).symm ((insertColour i Ψ).obj (kirbyColour k)) ≪≫
    Functor.isoWhiskerLeft (fromOtherPlaces _ i) ψ ≪≫
    Functor.isoWhiskerRight (otherPlacesIso _ i) ((insertColour i Ψ').obj (kirbyColour k)) ≪≫
      Functor.leftUnitor _⟩

end ParallelSlides

end FoamCat
