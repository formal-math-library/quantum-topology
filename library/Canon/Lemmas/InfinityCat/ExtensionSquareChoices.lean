import Canon.InfinityCat.ExchangeEquivalence
import Canon.InfinityCat.ExtensionSquare
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Change of identifications in an extension of a square

A transformation of a square lies over one of another square through identifications of the four
functors.  Other identifications change it by automorphisms of the four functors, when the maps at
the corners are fully faithful on the functors in question.  Such automorphisms do not matter for
the invertibility of the exchange map, nor does the choice of adjoints in the other square when its
transformation comes from exchanging adjoints twice.

## Main results

* `CategoryTheory.Bicategory.isIso_mateEquiv_iff_of_twist`: automorphisms of the sides of a square.
* `CategoryTheory.Bicategory.comp_eq_of_over`: change of identifications.
* `InfinityCat.isExchangeEquivalence_iff_of_isExtensionOfSquare`: invertibility of exchange maps.
-/

universe u

open CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B]

section Mates

variable {a b c d : B} {g g' : a ⟶ c} {h h' : b ⟶ d} {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d}
  {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The mate of a square composed with a 2-cell on its first side. -/
theorem mateEquiv_whiskerRight_comp (u : g' ⟶ g) (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ (u ▷ l₂ ≫ α) = r₁ ◁ u ≫ mateEquiv adj₁ adj₂ α := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ (g' ◁ adj₂.unit ≫ u ▷ (l₂ ≫ r₂)) ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
        adj₁.counit ▷ h ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- The mate of a square composed with a 2-cell on its last side. -/
theorem mateEquiv_comp_whiskerLeft (v : h ⟶ h') (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ (α ≫ l₁ ◁ v) = mateEquiv adj₁ adj₂ α ≫ v ▷ r₂ := by
  rw [mateEquiv_apply', mateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ⊗≫ r₁ ◁ α ▷ r₂ ⊗≫
        ((r₁ ≫ l₁) ◁ v ≫ adj₁.counit ▷ h') ▷ r₂ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Automorphisms of the four sides do not matter for the invertibility of the mate. -/
theorem isIso_mateEquiv_iff_of_twist {α α' : g ≫ l₂ ⟶ l₁ ≫ h} (x : g ⟶ g) (y : l₂ ⟶ l₂)
    (z : l₁ ⟶ l₁) (t : h ⟶ h) [IsIso x] [IsIso y] [IsIso z] [IsIso t]
    (w : α ≫ z ▷ h ≫ l₁ ◁ t = x ▷ l₂ ≫ g ◁ y ≫ α') :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso (mateEquiv adj₁ adj₂ α') := by
  have h₁ : mateEquiv adj₁ adj₂ (α ≫ z ▷ h ≫ l₁ ◁ t) =
      (conjugateEquiv adj₁ adj₁ z ▷ g ≫ mateEquiv adj₁ adj₂ α) ≫ t ▷ r₂ := by
    rw [← Category.assoc, mateEquiv_comp_whiskerLeft]
    exact congrArg (· ≫ _) (conjugateEquiv_mateEquiv_vcomp adj₁ adj₁ adj₂ z α)
  have h₂ : mateEquiv adj₁ adj₂ (x ▷ l₂ ≫ g ◁ y ≫ α') =
      r₁ ◁ x ≫ mateEquiv adj₁ adj₂ α' ≫ h ◁ conjugateEquiv adj₂ adj₂ y := by
    rw [mateEquiv_whiskerRight_comp]
    exact congrArg (_ ≫ ·) (mateEquiv_conjugateEquiv_vcomp adj₁ adj₂ adj₂ α' y)
  have key := h₁.symm.trans ((congrArg _ w).trans h₂)
  constructor <;> intro i
  · have : IsIso (r₁ ◁ x ≫ mateEquiv adj₁ adj₂ α' ≫ h ◁ conjugateEquiv adj₂ adj₂ y) := by
      rw [← key]; infer_instance
    have := IsIso.of_isIso_comp_left (r₁ ◁ x)
      (mateEquiv adj₁ adj₂ α' ≫ h ◁ conjugateEquiv adj₂ adj₂ y)
    exact IsIso.of_isIso_comp_right _ (h ◁ conjugateEquiv adj₂ adj₂ y)
  · have : IsIso ((conjugateEquiv adj₁ adj₁ z ▷ g ≫ mateEquiv adj₁ adj₂ α) ≫ t ▷ r₂) := by
      rw [key]; infer_instance
    have := IsIso.of_isIso_comp_right (conjugateEquiv adj₁ adj₁ z ▷ g ≫ mateEquiv adj₁ adj₂ α)
      (t ▷ r₂)
    exact IsIso.of_isIso_comp_left (conjugateEquiv adj₁ adj₁ z ▷ g) _

end Mates

/-- Iterated mates for two choices of the right adjoints correspond to each other. -/
theorem iteratedMate_comp {a b c d : B} {l₁ : a ⟶ b} {l₂ : c ⟶ d} {f₁ : a ⟶ c} {f₂ : b ⟶ d}
    {r₁ r₁' : b ⟶ a} {r₂ r₂' : d ⟶ c} {u₁ u₁' : c ⟶ a} {u₂ u₂' : d ⟶ b}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁) (adj₄ : f₂ ⊣ u₂)
    (adj₁' : l₁ ⊣ r₁') (adj₂' : l₂ ⊣ r₂') (adj₃' : f₁ ⊣ u₁') (adj₄' : f₂ ⊣ u₂')
    (t : f₁ ≫ l₂ ⟶ l₁ ≫ f₂) :
    mateEquiv adj₄ adj₃ (mateEquiv adj₁ adj₂ t) ≫
        conjugateEquiv adj₂ adj₂' (𝟙 _) ▷ u₁ ≫ r₂' ◁ conjugateEquiv adj₃ adj₃' (𝟙 _) =
      conjugateEquiv adj₄ adj₄' (𝟙 _) ▷ r₁ ≫ u₂' ◁ conjugateEquiv adj₁ adj₁' (𝟙 _) ≫
        mateEquiv adj₄' adj₃' (mateEquiv adj₁' adj₂' t) := by
  rw [iterated_mateEquiv_conjugateEquiv, iterated_mateEquiv_conjugateEquiv,
    ← conjugateEquiv_whiskerLeft adj₃ adj₂ adj₂', ← conjugateEquiv_whiskerRight adj₃ adj₃' adj₂',
    ← conjugateEquiv_whiskerLeft adj₁ adj₄ adj₄', ← conjugateEquiv_whiskerRight adj₁ adj₁' adj₄']
  simp only [conjugateEquiv_comp, whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id]

section Pasting

variable {P X Z Y P₀ X₀ Z₀ Y₀ : B} {q : P ⟶ X} {f : X ⟶ Y} {p : P ⟶ Z} {g : Z ⟶ Y} {jP : P ⟶ P₀}
  {jX : X ⟶ X₀} {jZ : Z ⟶ Z₀} {jY : Y ⟶ Y₀} {q₁ q₂ : P₀ ⟶ X₀} {f₁ f₂ : X₀ ⟶ Y₀} {p₁ p₂ : P₀ ⟶ Z₀}
  {g₁ g₂ : Z₀ ⟶ Y₀}

/-- The identification of a composite that comes from those of its factors. -/
abbrev pasted (θq : jP ≫ q₁ ⟶ q ≫ jX) (θf : jX ≫ f₁ ⟶ f ≫ jY) :
    jP ≫ q₁ ≫ f₁ ⟶ (q ≫ f) ≫ jY :=
  (α_ _ _ _).inv ≫ θq ▷ f₁ ≫ (α_ _ _ _).hom ≫ q ◁ θf ≫ (α_ _ _ _).inv

/-- Endomorphisms of the factors that correspond to maps of the other functors do so for the
composites. -/
theorem pasted_comp {θq : jP ≫ q₁ ⟶ q ≫ jX} {θf : jX ≫ f₁ ⟶ f ≫ jY} {θq' : jP ≫ q₂ ⟶ q ≫ jX}
    {θf' : jX ≫ f₂ ⟶ f ≫ jY} {ρq : q₁ ⟶ q₂} {ρf : f₁ ⟶ f₂} {u : q ⟶ q} {v : f ⟶ f}
    (hu : θq ≫ u ▷ jX = jP ◁ ρq ≫ θq') (hv : θf ≫ v ▷ jY = jX ◁ ρf ≫ θf') :
    pasted θq θf ≫ (u ▷ f ≫ q ◁ v) ▷ jY = jP ◁ (ρq ▷ f₁ ≫ q₂ ◁ ρf) ≫ pasted θq' θf' := by
  calc
    _ = 𝟙 _ ⊗≫ θq ▷ f₁ ⊗≫ (q ◁ θf ≫ u ▷ (f ≫ jY)) ⊗≫ q ◁ v ▷ jY ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ (θq ≫ u ▷ jX) ▷ f₁ ⊗≫ q ◁ (θf ≫ v ▷ jY) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ jP ◁ ρq ▷ f₁ ⊗≫ (θq' ▷ f₁ ≫ (q ≫ jX) ◁ ρf) ⊗≫ q ◁ θf' ⊗≫ 𝟙 _ := by
      rw [hu, hv]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Two 2-cells over corresponding ones, for different identifications of the four sides, differ by
the automorphisms of the four sides that change the identifications into one another. -/
theorem comp_eq_of_over {θq : jP ≫ q₁ ⟶ q ≫ jX} {θf : jX ≫ f₁ ⟶ f ≫ jY} {θp : jP ≫ p₁ ⟶ p ≫ jZ}
    {θg : jZ ≫ g₁ ⟶ g ≫ jY} {θq' : jP ≫ q₂ ⟶ q ≫ jX} {θf' : jX ≫ f₂ ⟶ f ≫ jY}
    {θp' : jP ≫ p₂ ⟶ p ≫ jZ} {θg' : jZ ≫ g₂ ⟶ g ≫ jY} [IsIso θq] [IsIso θf] {ρq : q₁ ⟶ q₂}
    {ρf : f₁ ⟶ f₂} {ρp : p₁ ⟶ p₂} {ρg : g₁ ⟶ g₂} {uq : q ⟶ q} {uf : f ⟶ f} {up : p ⟶ p} {ug : g ⟶ g}
    (hq : θq ≫ uq ▷ jX = jP ◁ ρq ≫ θq') (hf : θf ≫ uf ▷ jY = jX ◁ ρf ≫ θf')
    (hp : θp ≫ up ▷ jZ = jP ◁ ρp ≫ θp') (hg : θg ≫ ug ▷ jY = jZ ◁ ρg ≫ θg')
    {β : q₁ ≫ f₁ ⟶ p₁ ≫ g₁} {β' : q₂ ≫ f₂ ⟶ p₂ ≫ g₂}
    (hβ : β ≫ ρp ▷ g₁ ≫ p₂ ◁ ρg = ρq ▷ f₁ ≫ q₂ ◁ ρf ≫ β') {α α' : q ≫ f ⟶ p ≫ g}
    (h : pasted θq θf ≫ α ▷ jY = jP ◁ β ≫ pasted θp θg)
    (h' : pasted θq' θf' ≫ α' ▷ jY = jP ◁ β' ≫ pasted θp' θg')
    (hj : Function.Injective fun m : q ≫ f ⟶ p ≫ g => m ▷ jY) :
    α ≫ up ▷ g ≫ p ◁ ug = uq ▷ f ≫ q ◁ uf ≫ α' := by
  refine hj ((cancel_epi (pasted θq θf)).1 ?_)
  calc
    _ = (pasted θq θf ≫ α ▷ jY) ≫ (up ▷ g ≫ p ◁ ug) ▷ jY := by simp
    _ = jP ◁ β ≫ pasted θp θg ≫ (up ▷ g ≫ p ◁ ug) ▷ jY := by rw [h, Category.assoc]
    _ = jP ◁ (β ≫ ρp ▷ g₁ ≫ p₂ ◁ ρg) ≫ pasted θp' θg' := by rw [pasted_comp hp hg]; simp
    _ = jP ◁ (ρq ▷ f₁ ≫ q₂ ◁ ρf) ≫ jP ◁ β' ≫ pasted θp' θg' := by rw [hβ]; simp
    _ = (pasted θq θf ≫ (uq ▷ f ≫ q ◁ uf) ▷ jY) ≫ α' ▷ jY := by
      rw [← h', pasted_comp hq hf]
      exact (Category.assoc _ _ _).symm
    _ = _ := by simp

/-- Two 2-cells over the same one, through the same identifications, agree. -/
theorem eq_of_over {θq : jP ≫ q₁ ⟶ q ≫ jX} {θf : jX ≫ f₁ ⟶ f ≫ jY} (iq : IsIso θq) (if' : IsIso θf)
    {α α' : q ≫ f ⟶ p ≫ g} (h : pasted θq θf ≫ α ▷ jY = pasted θq θf ≫ α' ▷ jY)
    (hj : Function.Injective fun m : q ≫ f ⟶ p ≫ g => m ▷ jY) : α = α' :=
  hj ((cancel_epi (pasted θq θf)).1 h)

/-- An endomorphism is invertible when its image under a functor that is bijective on endomorphisms
is. -/
theorem exists_isIso_whiskerRight_eq (hj : Function.Bijective fun m : q ⟶ q => m ▷ jX)
    (w : q ≫ jX ⟶ q ≫ jX) [IsIso w] : ∃ u : q ⟶ q, IsIso u ∧ u ▷ jX = w := by
  obtain ⟨u, hu⟩ := hj.2 w
  obtain ⟨v, hv⟩ := hj.2 (inv w)
  dsimp only at hu hv
  refine ⟨u, ⟨v, hj.1 ?_, hj.1 ?_⟩, hu⟩
  · simp [hu, hv]
  · simp [hu, hv]

/-- **Change of adjoints and identifications**: two 2-cells over iterated mates of one square, for
different adjoints and identifications of the four sides, have mates that are invertible
together. -/
theorem isIso_mateEquiv_iff_of_over {lq : X₀ ⟶ P₀} {lf : Y₀ ⟶ X₀} {lp : Z₀ ⟶ P₀} {lg : Y₀ ⟶ Z₀}
    {aq : lq ⊣ q₁} {af : lf ⊣ f₁} {ap : lp ⊣ p₁} {ag : lg ⊣ g₁} {aq' : lq ⊣ q₂} {af' : lf ⊣ f₂}
    {ap' : lp ⊣ p₂} {ag' : lg ⊣ g₂} {t : lg ≫ lp ⟶ lf ≫ lq} {θq : jP ≫ q₁ ⟶ q ≫ jX}
    {θf : jX ≫ f₁ ⟶ f ≫ jY} {θp : jP ≫ p₁ ⟶ p ≫ jZ} {θg : jZ ≫ g₁ ⟶ g ≫ jY}
    {θq' : jP ≫ q₂ ⟶ q ≫ jX} {θf' : jX ≫ f₂ ⟶ f ≫ jY} {θp' : jP ≫ p₂ ⟶ p ≫ jZ}
    {θg' : jZ ≫ g₂ ⟶ g ≫ jY} (hθ : IsIso θq ∧ IsIso θf ∧ IsIso θp ∧ IsIso θg)
    (hθ' : IsIso θq' ∧ IsIso θf' ∧ IsIso θp' ∧ IsIso θg') {α α' : q ≫ f ⟶ p ≫ g}
    (h : pasted θq θf ≫ α ▷ jY = jP ◁ mateEquiv aq ag (mateEquiv af ap t) ≫ pasted θp θg)
    (h' : pasted θq' θf' ≫ α' ▷ jY =
      jP ◁ mateEquiv aq' ag' (mateEquiv af' ap' t) ≫ pasted θp' θg')
    (hq : Function.Bijective fun m : q ⟶ q => m ▷ jX)
    (hf : Function.Bijective fun m : f ⟶ f => m ▷ jY)
    (hp : Function.Bijective fun m : p ⟶ p => m ▷ jZ)
    (hg : Function.Bijective fun m : g ⟶ g => m ▷ jY)
    (hj : Function.Injective fun m : q ≫ f ⟶ p ≫ g => m ▷ jY) {p' : Z ⟶ P} {f' : Y ⟶ X}
    (adj₁ : p ⊣ p') (adj₂ : f ⊣ f') :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso (mateEquiv adj₁ adj₂ α') := by
  obtain ⟨_, _, _, _⟩ := hθ
  obtain ⟨_, _, _, _⟩ := hθ'
  obtain ⟨uq, _, eq⟩ := exists_isIso_whiskerRight_eq hq
    (inv θq ≫ jP ◁ conjugateEquiv aq aq' (𝟙 _) ≫ θq')
  obtain ⟨uf, _, ef⟩ := exists_isIso_whiskerRight_eq hf
    (inv θf ≫ jX ◁ conjugateEquiv af af' (𝟙 _) ≫ θf')
  obtain ⟨up, _, ep⟩ := exists_isIso_whiskerRight_eq hp
    (inv θp ≫ jP ◁ conjugateEquiv ap ap' (𝟙 _) ≫ θp')
  obtain ⟨ug, _, eg⟩ := exists_isIso_whiskerRight_eq hg
    (inv θg ≫ jZ ◁ conjugateEquiv ag ag' (𝟙 _) ≫ θg')
  exact isIso_mateEquiv_iff_of_twist adj₁ adj₂ uq uf up ug (comp_eq_of_over
    (by simp [eq]) (by simp [ef]) (by simp [ep]) (by simp [eg])
    (iteratedMate_comp af ap ag aq af' ap' ag' aq' t) h h' hj)

end Pasting

end CategoryTheory.Bicategory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells Bicategory

section

variable {A B C D A' B' C' D' : SSet.QCat.{u}} {jA : A ⟶ A'} {jB : B ⟶ B'} {jC : C ⟶ C'}
  {jD : D ⟶ D'} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {d : C ⟶ D} {a' : A' ⟶ B'} {b' : B' ⟶ D'}
  {c' : A' ⟶ C'} {d' : C' ⟶ D'}

/-- The identification of a composite is given by the two homotopies one after the other. -/
theorem pasted_twoCell {θa : A.obj ⊗ Δ[1] ⟶ B'.obj} (a₀ : ι₀ ≫ θa = (jA ≫ a').hom)
    (a₁ : ι₁ ≫ θa = (a ≫ jB).hom) {θb : B.obj ⊗ Δ[1] ⟶ D'.obj}
    (b₀ : ι₀ ≫ θb = (jB ≫ b').hom) (b₁ : ι₁ ≫ θb = (b ≫ jD).hom)
    (p₀ : ι₀ ≫ θa ≫ b'.hom = (jA ≫ a' ≫ b').hom) (p₁ : ι₁ ≫ θa ≫ b'.hom = (a ≫ jB ≫ b').hom)
    (q₀ : ι₀ ≫ (a.hom ▷ Δ[1]) ≫ θb = (a ≫ jB ≫ b').hom)
    (q₁ : ι₁ ≫ (a.hom ▷ Δ[1]) ≫ θb = ((a ≫ b) ≫ jD).hom) :
    pasted (twoCell θa a₀ a₁) (twoCell θb b₀ b₁) = twoCell _ p₀ p₁ ≫ twoCell _ q₀ q₁ := by
  have h₁ : (Bicategory.associator jA a' b').inv ≫ Bicategory.whiskerRight (twoCell θa a₀ a₁) b' ≫
      (Bicategory.associator a jB b').hom = twoCell _ p₀ p₁ :=
    (congrArg₂ (· ≫ ·) (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso jA a' b'))
      (congrArg₂ (· ≫ ·) (twoCell_whiskerRight θa a₀ a₁ b' p₀ p₁)
        (congrArg Iso.hom (Bicategory.Strict.associator_eqToIso a jB b')))).trans
      ((congrArg (_ ≫ ·) (twoCell_comp_eqToHom _ p₀ p₁ (Category.assoc a jB b') p₁)).trans
        (eqToHom_comp_twoCell _ p₀ p₁ (Category.assoc jA a' b').symm p₀))
  have h₂ : Bicategory.whiskerLeft a (twoCell θb b₀ b₁) ≫ (Bicategory.associator a b jD).inv =
      twoCell _ q₀ q₁ :=
    (congrArg₂ (· ≫ ·) (whiskerLeft_twoCell θb b₀ b₁ a q₀ q₁)
      (congrArg Iso.inv (Bicategory.Strict.associator_eqToIso a b jD))).trans
      (twoCell_comp_eqToHom _ q₀ q₁ (Category.assoc a b jD).symm q₁)
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) h₁ h₂)
  simp only [Category.assoc]

/-- The 2-cells of an extension of a square: the two composites agree. -/
theorem IsExtensionOfSquare.pasted_comp {θa : A.obj ⊗ Δ[1] ⟶ B'.obj} {θb : B.obj ⊗ Δ[1] ⟶ D'.obj}
    {θc : A.obj ⊗ Δ[1] ⟶ C'.obj} {θd : C.obj ⊗ Δ[1] ⟶ D'.obj} {β : A.obj ⊗ Δ[1] ⟶ D.obj}
    {α : A'.obj ⊗ Δ[1] ⟶ D'.obj}
    (h : IsExtensionOfSquare jA.hom jB.hom jC.hom jD.hom a.hom b.hom c.hom d.hom a'.hom b'.hom
      c'.hom d'.hom θa θb θc θd β α)
    (a₀ : ι₀ ≫ θa = (jA ≫ a').hom) (a₁ : ι₁ ≫ θa = (a ≫ jB).hom)
    (b₀ : ι₀ ≫ θb = (jB ≫ b').hom) (b₁ : ι₁ ≫ θb = (b ≫ jD).hom)
    (c₀ : ι₀ ≫ θc = (jA ≫ c').hom) (c₁ : ι₁ ≫ θc = (c ≫ jC).hom)
    (d₀ : ι₀ ≫ θd = (jC ≫ d').hom) (d₁ : ι₁ ≫ θd = (d ≫ jD).hom)
    (β₀ : ι₀ ≫ β = (a ≫ b).hom) (β₁ : ι₁ ≫ β = (c ≫ d).hom)
    (α₀ : ι₀ ≫ α = (a' ≫ b').hom) (α₁ : ι₁ ≫ α = (c' ≫ d').hom) :
    pasted (twoCell θa a₀ a₁) (twoCell θb b₀ b₁) ≫ Bicategory.whiskerRight (twoCell β β₀ β₁) jD =
      Bicategory.whiskerLeft jA (twoCell α α₀ α₁) ≫
        pasted (twoCell θc c₀ c₁) (twoCell θd d₀ d₁) := by
  obtain ⟨-, -, -, -, -, -, σ, σ', τ, τ', σ₂, σ₀, σ'₂, σ'₀, τ₂, τ₀, τ'₂, τ'₀, στ⟩ := h
  have p₀ : ι₀ ≫ θa ≫ b'.hom = (jA ≫ a' ≫ b').hom := by rw [← Category.assoc, a₀]; rfl
  have p₁ : ι₁ ≫ θa ≫ b'.hom = (a ≫ jB ≫ b').hom := by rw [← Category.assoc, a₁]; rfl
  have q₀ : ι₀ ≫ (a.hom ▷ Δ[1]) ≫ θb = (a ≫ jB ≫ b').hom := by rw [ι₀_comp_assoc, b₀]; rfl
  have q₁ : ι₁ ≫ (a.hom ▷ Δ[1]) ≫ θb = ((a ≫ b) ≫ jD).hom := by rw [ι₁_comp_assoc, b₁]; rfl
  have s₀ : ι₀ ≫ θc ≫ d'.hom = (jA ≫ c' ≫ d').hom := by rw [← Category.assoc, c₀]; rfl
  have s₁ : ι₁ ≫ θc ≫ d'.hom = (c ≫ jC ≫ d').hom := by rw [← Category.assoc, c₁]; rfl
  have t₀ : ι₀ ≫ (c.hom ▷ Δ[1]) ≫ θd = (c ≫ jC ≫ d').hom := by rw [ι₀_comp_assoc, d₀]; rfl
  have t₁ : ι₁ ≫ (c.hom ▷ Δ[1]) ≫ θd = ((c ≫ d) ≫ jD).hom := by rw [ι₁_comp_assoc, d₁]; rfl
  have v₀ : ι₀ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ a' ≫ b').hom := by rw [ι₀_comp_assoc, α₀]; rfl
  have v₁ : ι₁ ≫ (jA.hom ▷ Δ[1]) ≫ α = (jA ≫ c' ≫ d').hom := by rw [ι₁_comp_assoc, α₁]; rfl
  have r₀ : ι₀ ≫ β ≫ jD.hom = ((a ≫ b) ≫ jD).hom := by rw [← Category.assoc, β₀]; rfl
  have r₁ : ι₁ ≫ β ≫ jD.hom = ((c ≫ d) ≫ jD).hom := by rw [← Category.assoc, β₁]; rfl
  have x₀ : ι₀ ≫ (A.obj ◁ stdSimplex.δ 1) ≫ σ = (jA ≫ a' ≫ b').hom := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, σ₂, p₀]
  have x₁ : ι₁ ≫ (A.obj ◁ stdSimplex.δ 1) ≫ σ = ((a ≫ b) ≫ jD).hom := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, σ₀, q₁]
  have y₀ : ι₀ ≫ (A.obj ◁ stdSimplex.δ 1) ≫ τ = (jA ≫ a' ≫ b').hom := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, τ₂, v₀]
  have y₁ : ι₁ ≫ (A.obj ◁ stdSimplex.δ 1) ≫ τ = (c ≫ jC ≫ d').hom := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, τ₀, s₁]
  have z₀ : ι₀ ≫ (A.obj ◁ stdSimplex.δ 1) ≫ σ' = (jA ≫ a' ≫ b').hom := by
    rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, σ'₂, x₀]
  have z₁ : ι₁ ≫ (A.obj ◁ stdSimplex.δ 1) ≫ σ' = ((c ≫ d) ≫ jD).hom := by
    rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, σ'₀, r₁]
  have e₁ : twoCell _ p₀ p₁ ≫ twoCell _ q₀ q₁ = twoCell _ x₀ x₁ :=
    (twoCell_comp_twoCell_iff _ _ _ p₀ p₁ q₀ q₁ x₀ x₁).2 ⟨σ, σ₂, σ₀, rfl⟩
  have e₂ : twoCell _ x₀ x₁ ≫ twoCell _ r₀ r₁ = twoCell _ z₀ z₁ :=
    (twoCell_comp_twoCell_iff _ _ _ x₀ x₁ r₀ r₁ z₀ z₁).2 ⟨σ', σ'₂, σ'₀, rfl⟩
  have e₃ : twoCell _ v₀ v₁ ≫ twoCell _ s₀ s₁ = twoCell _ y₀ y₁ :=
    (twoCell_comp_twoCell_iff _ _ _ v₀ v₁ s₀ s₁ y₀ y₁).2 ⟨τ, τ₂, τ₀, rfl⟩
  have e₄ : twoCell _ y₀ y₁ ≫ twoCell _ t₀ t₁ = twoCell _ z₀ z₁ :=
    (twoCell_comp_twoCell_iff _ _ _ y₀ y₁ t₀ t₁ z₀ z₁).2 ⟨τ', τ'₂, τ'₀, στ.symm⟩
  refine (congrArg₂ (· ≫ ·) ((pasted_twoCell a₀ a₁ b₀ b₁ p₀ p₁ q₀ q₁).trans e₁)
    (twoCell_whiskerRight β β₀ β₁ jD r₀ r₁)).trans (e₂.trans ?_)
  refine (e₄.symm.trans ((congrArg (· ≫ _) e₃.symm).trans (Category.assoc _ _ _))).trans ?_
  exact (congrArg₂ (· ≫ ·) (whiskerLeft_twoCell α α₀ α₁ jA v₀ v₁)
    (pasted_twoCell c₀ c₁ d₀ d₁ s₀ s₁ t₀ t₁)).symm

end

/-- The exchange map of a square is invertible exactly when the mate of its 2-cell is. -/
theorem isExchangeEquivalence_iff_isIso {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    {F' : C' ⟶ D'} {G' : D' ⟶ C'} (adj : InfinityCat.Adjunction F G)
    (adj' : InfinityCat.Adjunction F' G') (a : C ⟶ C') (b : D ⟶ D')
    (α : C.obj ⊗ Δ[1] ⟶ D'.obj) (α₀ : ι₀ ≫ α = (a ≫ F').hom) (α₁ : ι₁ ≫ α = (F ≫ b).hom) :
    IsExchangeEquivalence adj adj' a b α ↔
      IsIso (Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction
        (twoCell α α₀ α₁)) := by
  obtain ⟨d, d₀, d₁, hd, e⟩ := adj.exists_isExchangeMap adj' a b α α₀ α₁
  rw [← e]
  refine ⟨fun ⟨d', hd', hi⟩ => isIso_twoCell d d₀ d₁
    ((Adjunction.isInvertibleTransformation_iff_of_isExchangeMap hd' hd).1 hi), fun hi =>
    ⟨d, hd, @isInvertibleTransformation_of_isIso_twoCell _ _ _ _ d d₀ d₁ hi⟩⟩

/-- The 2-cell of an exchange map is the mate of the one of the square. -/
theorem twoCell_eq_mateEquiv {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'}
    {G' : D' ⟶ C'} {adj : InfinityCat.Adjunction F G} {adj' : InfinityCat.Adjunction F' G'}
    {a : C ⟶ C'} {b : D ⟶ D'} {α : C.obj ⊗ Δ[1] ⟶ D'.obj} {d : D.obj ⊗ Δ[1] ⟶ C'.obj}
    (h : IsExchangeMap adj adj' a b α d) (α₀ : ι₀ ≫ α = (a ≫ F').hom)
    (α₁ : ι₁ ≫ α = (F ≫ b).hom) (d₀ : ι₀ ≫ d = (G ≫ a).hom) (d₁ : ι₁ ≫ d = (b ≫ G').hom) :
    twoCell d d₀ d₁ = Bicategory.mateEquiv adj.twoCellAdjunction adj'.twoCellAdjunction
      (twoCell α α₀ α₁) := by
  obtain ⟨d', d₀', d₁', hd', e⟩ := adj.exists_isExchangeMap adj' a b α α₀ α₁
  exact (Adjunction.twoCell_eq_of_isExchangeMap h hd').trans e

/-- The 2-cell of an exchange map of an exchange map is the iterated mate. -/
theorem twoCell_eq_iteratedMate {A B C D : SSet.QCat.{u}} {l₁ : A ⟶ B} {r₁ : B ⟶ A} {f₁ : A ⟶ C}
    {u₁ : C ⟶ A} {f₂ : B ⟶ D} {u₂ : D ⟶ B} {l₂ : C ⟶ D} {r₂ : D ⟶ C}
    {adj₁ : InfinityCat.Adjunction l₁ r₁} {adj₂ : InfinityCat.Adjunction l₂ r₂}
    {adj₃ : InfinityCat.Adjunction f₁ u₁} {adj₄ : InfinityCat.Adjunction f₂ u₂}
    {t : A.obj ⊗ Δ[1] ⟶ D.obj} {γ : B.obj ⊗ Δ[1] ⟶ C.obj} {β : D.obj ⊗ Δ[1] ⟶ A.obj}
    (hγ : IsExchangeMap adj₁ adj₂ f₁ f₂ t γ) (hβ : IsExchangeMap adj₄ adj₃ r₁ r₂ γ β) :
    twoCell (f := u₂ ≫ r₁) (g := r₂ ≫ u₁) β hβ.2.2.1 hβ.2.2.2.1 =
      Bicategory.mateEquiv adj₄.twoCellAdjunction adj₃.twoCellAdjunction
        (Bicategory.mateEquiv adj₁.twoCellAdjunction adj₂.twoCellAdjunction
          (twoCell t hγ.1 hγ.2.1)) :=
  (twoCell_eq_mateEquiv hβ hβ.1 hβ.2.1 hβ.2.2.1 hβ.2.2.2.1).trans
    (congrArg _ (twoCell_eq_mateEquiv hγ hγ.1 hγ.2.1 hγ.2.2.1 hγ.2.2.2.1))

/-- **Uniqueness**: transformations of one square that lie, through the same identifications, over
the transformation that comes from a square of left adjoints by exchanging adjoints twice, agree. -/
theorem twoCell_eq_of_isExtensionOfSquare {P X Z Y P₀ X₀ Z₀ Y₀ : SSet.QCat.{u}} {jP : P ⟶ P₀}
    {jX : X ⟶ X₀} {jZ : Z ⟶ Z₀} {jY : Y ⟶ Y₀} {q : P ⟶ X} {f : X ⟶ Y} {p : P ⟶ Z} {g : Z ⟶ Y}
    {lq : X₀ ⟶ P₀} {lf : Y₀ ⟶ X₀} {lp : Z₀ ⟶ P₀} {lg : Y₀ ⟶ Z₀} {q₁ : P₀ ⟶ X₀} {f₁ : X₀ ⟶ Y₀}
    {p₁ : P₀ ⟶ Z₀} {g₁ : Z₀ ⟶ Y₀} {aq : InfinityCat.Adjunction lq q₁}
    {af : InfinityCat.Adjunction lf f₁} {ap : InfinityCat.Adjunction lp p₁}
    {ag : InfinityCat.Adjunction lg g₁} {t : Y₀.obj ⊗ Δ[1] ⟶ P₀.obj}
    {γ γ' : X₀.obj ⊗ Δ[1] ⟶ Z₀.obj} {β β' : P₀.obj ⊗ Δ[1] ⟶ Y₀.obj}
    (hγ : IsExchangeMap af ap lg lq t γ) (hβ : IsExchangeMap aq ag f₁ p₁ γ β)
    (hγ' : IsExchangeMap af ap lg lq t γ') (hβ' : IsExchangeMap aq ag f₁ p₁ γ' β')
    {θq : P.obj ⊗ Δ[1] ⟶ X₀.obj} {θf : X.obj ⊗ Δ[1] ⟶ Y₀.obj} {θp : P.obj ⊗ Δ[1] ⟶ Z₀.obj}
    {θg : Z.obj ⊗ Δ[1] ⟶ Y₀.obj} {α α' : P.obj ⊗ Δ[1] ⟶ Y.obj}
    (h : IsExtensionOfSquare jP.hom jX.hom jZ.hom jY.hom q.hom f.hom p.hom g.hom q₁.hom f₁.hom
      p₁.hom g₁.hom θq θf θp θg α β)
    (h' : IsExtensionOfSquare jP.hom jX.hom jZ.hom jY.hom q.hom f.hom p.hom g.hom q₁.hom f₁.hom
      p₁.hom g₁.hom θq θf θp θg α' β')
    (hj : Function.Injective fun m : q ≫ f ⟶ p ≫ g => Bicategory.whiskerRight m jY) :
    twoCell (f := q ≫ f) (g := p ≫ g) α h.2.2.2.2.1.1 h.2.2.2.2.1.2 =
      twoCell α' h'.2.2.2.2.1.1 h'.2.2.2.2.1.2 := by
  have := X₀.property
  have := Y₀.property
  have E := h.pasted_comp h.1.1 h.1.2.1 h.2.1.1 h.2.1.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.2.1.1
    h.2.2.2.1.2.1 h.2.2.2.2.1.1 h.2.2.2.2.1.2 hβ.2.2.1 hβ.2.2.2.1
  have E' := h'.pasted_comp h.1.1 h.1.2.1 h.2.1.1 h.2.1.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.2.1.1
    h.2.2.2.1.2.1 h'.2.2.2.2.1.1 h'.2.2.2.2.1.2 hβ'.2.2.1 hβ'.2.2.2.1
  rw [twoCell_eq_iteratedMate hγ hβ] at E
  rw [twoCell_eq_iteratedMate hγ' hβ'] at E'
  exact Bicategory.eq_of_over (isIso_twoCell θq (f := jP ≫ q₁) (g := q ≫ jX) h.1.1 h.1.2.1 h.1.2.2)
    (isIso_twoCell θf (f := jX ≫ f₁) (g := f ≫ jY) h.2.1.1 h.2.1.2.1 h.2.1.2.2) (E.trans E'.symm) hj

/-- **Change of adjoints and identifications.**  Let `α` and `α'` be transformations of one square
that lie over the two transformations which come from a square of left adjoints by exchanging
adjoints twice, for two choices of the adjoints and of the identifications of the four functors.
When composition with the maps at the corners is bijective on the transformations in question, the
exchange maps of `α` and `α'` are invertible together. -/
theorem isExchangeEquivalence_iff_of_isExtensionOfSquare {P X Z Y P₀ X₀ Z₀ Y₀ : SSet.QCat.{u}}
    {jP : P ⟶ P₀} {jX : X ⟶ X₀} {jZ : Z ⟶ Z₀} {jY : Y ⟶ Y₀} {q : P ⟶ X} {f : X ⟶ Y} {p : P ⟶ Z}
    {g : Z ⟶ Y} {lq : X₀ ⟶ P₀} {lf : Y₀ ⟶ X₀} {lp : Z₀ ⟶ P₀} {lg : Y₀ ⟶ Z₀} {q₁ q₂ : P₀ ⟶ X₀}
    {f₁ f₂ : X₀ ⟶ Y₀} {p₁ p₂ : P₀ ⟶ Z₀} {g₁ g₂ : Z₀ ⟶ Y₀} {aq : InfinityCat.Adjunction lq q₁}
    {af : InfinityCat.Adjunction lf f₁} {ap : InfinityCat.Adjunction lp p₁}
    {ag : InfinityCat.Adjunction lg g₁} {aq' : InfinityCat.Adjunction lq q₂}
    {af' : InfinityCat.Adjunction lf f₂} {ap' : InfinityCat.Adjunction lp p₂}
    {ag' : InfinityCat.Adjunction lg g₂} {t : Y₀.obj ⊗ Δ[1] ⟶ P₀.obj}
    {γ γ' : X₀.obj ⊗ Δ[1] ⟶ Z₀.obj} {β β' : P₀.obj ⊗ Δ[1] ⟶ Y₀.obj}
    (hγ : IsExchangeMap af ap lg lq t γ) (hβ : IsExchangeMap aq ag f₁ p₁ γ β)
    (hγ' : IsExchangeMap af' ap' lg lq t γ') (hβ' : IsExchangeMap aq' ag' f₂ p₂ γ' β')
    {θq θq' : P.obj ⊗ Δ[1] ⟶ X₀.obj} {θf θf' : X.obj ⊗ Δ[1] ⟶ Y₀.obj}
    {θp θp' : P.obj ⊗ Δ[1] ⟶ Z₀.obj} {θg θg' : Z.obj ⊗ Δ[1] ⟶ Y₀.obj}
    {α α' : P.obj ⊗ Δ[1] ⟶ Y.obj}
    (h : IsExtensionOfSquare jP.hom jX.hom jZ.hom jY.hom q.hom f.hom p.hom g.hom q₁.hom f₁.hom
      p₁.hom g₁.hom θq θf θp θg α β)
    (h' : IsExtensionOfSquare jP.hom jX.hom jZ.hom jY.hom q.hom f.hom p.hom g.hom q₂.hom f₂.hom
      p₂.hom g₂.hom θq' θf' θp' θg' α' β')
    (hq : Function.Bijective fun m : q ⟶ q => Bicategory.whiskerRight m jX)
    (hf : Function.Bijective fun m : f ⟶ f => Bicategory.whiskerRight m jY)
    (hp : Function.Bijective fun m : p ⟶ p => Bicategory.whiskerRight m jZ)
    (hg : Function.Bijective fun m : g ⟶ g => Bicategory.whiskerRight m jY)
    (hj : Function.Injective fun m : q ≫ f ⟶ p ≫ g => Bicategory.whiskerRight m jY)
    {p' : Z ⟶ P} {f' : Y ⟶ X} (adj : InfinityCat.Adjunction p p')
    (adj' : InfinityCat.Adjunction f f') :
    IsExchangeEquivalence adj adj' q g α ↔ IsExchangeEquivalence adj adj' q g α' := by
  have α₀ : ι₀ ≫ α = (q ≫ f).hom := h.2.2.2.2.1.1
  have α₁ : ι₁ ≫ α = (p ≫ g).hom := h.2.2.2.2.1.2
  have α₀' : ι₀ ≫ α' = (q ≫ f).hom := h'.2.2.2.2.1.1
  have α₁' : ι₁ ≫ α' = (p ≫ g).hom := h'.2.2.2.2.1.2
  have := P₀.property
  have := X₀.property
  have := Z₀.property
  have := Y₀.property
  rw [isExchangeEquivalence_iff_isIso adj adj' q g α α₀ α₁,
    isExchangeEquivalence_iff_isIso adj adj' q g α' α₀' α₁']
  have E := h.pasted_comp h.1.1 h.1.2.1 h.2.1.1 h.2.1.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.2.1.1
    h.2.2.2.1.2.1 α₀ α₁ hβ.2.2.1 hβ.2.2.2.1
  have E' := h'.pasted_comp h'.1.1 h'.1.2.1 h'.2.1.1 h'.2.1.2.1 h'.2.2.1.1 h'.2.2.1.2.1 h'.2.2.2.1.1
    h'.2.2.2.1.2.1 α₀' α₁' hβ'.2.2.1 hβ'.2.2.2.1
  rw [twoCell_eq_iteratedMate hγ hβ] at E
  rw [twoCell_eq_iteratedMate hγ' hβ'] at E'
  exact Bicategory.isIso_mateEquiv_iff_of_over
    ⟨isIso_twoCell θq (f := jP ≫ q₁) (g := q ≫ jX) h.1.1 h.1.2.1 h.1.2.2,
      isIso_twoCell θf (f := jX ≫ f₁) (g := f ≫ jY) h.2.1.1 h.2.1.2.1 h.2.1.2.2,
      isIso_twoCell θp (f := jP ≫ p₁) (g := p ≫ jZ) h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2,
      isIso_twoCell θg (f := jZ ≫ g₁) (g := g ≫ jY) h.2.2.2.1.1 h.2.2.2.1.2.1 h.2.2.2.1.2.2⟩
    ⟨isIso_twoCell θq' (f := jP ≫ q₂) (g := q ≫ jX) h'.1.1 h'.1.2.1 h'.1.2.2,
      isIso_twoCell θf' (f := jX ≫ f₂) (g := f ≫ jY) h'.2.1.1 h'.2.1.2.1 h'.2.1.2.2,
      isIso_twoCell θp' (f := jP ≫ p₂) (g := p ≫ jZ) h'.2.2.1.1 h'.2.2.1.2.1 h'.2.2.1.2.2,
      isIso_twoCell θg' (f := jZ ≫ g₂) (g := g ≫ jY) h'.2.2.2.1.1 h'.2.2.2.1.2.1
        h'.2.2.2.1.2.2⟩ E E' hq hf hp hg hj _ _

end InfinityCat
