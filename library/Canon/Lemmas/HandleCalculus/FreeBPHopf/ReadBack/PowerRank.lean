/-
Powers of the generator of a presented category, and layers as placed morphisms.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Power
import Canon.Lemmas.HandleCalculus.FreeBPHopf.WordInduction

/-!
# Powers of the generator

In a presented category the power of the generator with `n` factors is the object of rank `n`.
A morphism placed below `k` factors of an element is composition with the layer that has `k`
strands to the left of it.

* `HandleCalculus.FreeBP.rankElem`: a morphism as an element of a power of the generator.
* `HandleCalculus.FreeBP.place_rankElem`: placing is composition with a layer.
-/

universe u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory PROB PROB.Presented

variable {G : ℕ → ℕ → Type u} {R : ∀ a b : ℕ, Word G a b → Word G a b → Prop}

/-- A power of the generator is the object of that rank. -/
theorem pow_generator : ∀ n : ℕ, pow (⟨1⟩ : Presented R) n = ⟨n⟩
  | 0 => rfl
  | n + 1 => by
    change (⟨1⟩ : Presented R) ⊗ pow (⟨1⟩ : Presented R) n = ⟨n + 1⟩
    rw [pow_generator n]
    exact Presented.ext (Nat.add_comm 1 n)

/-- An object is a power of the generator. -/
theorem pow_rank (X : Presented R) : pow (⟨1⟩ : Presented R) X.rank = X :=
  pow_generator X.rank

/-- A morphism between ranks, between powers of the generator. -/
def powHom {a b : ℕ} (f : (⟨a⟩ : Presented R) ⟶ ⟨b⟩) :
    pow (⟨1⟩ : Presented R) a ⟶ pow (⟨1⟩ : Presented R) b :=
  eqToHom (pow_generator a) ≫ f ≫ eqToHom (pow_generator b).symm

/-- A morphism as an element of a power of the generator. -/
def rankElem {A Y : Presented R} (x : A ⟶ Y) : Elem A (⟨1⟩ : Presented R) :=
  ⟨Y.rank, x ≫ eqToHom (pow_rank Y).symm⟩

/-- The number of factors of an element. -/
theorem rankElem_fst {A Y : Presented R} (x : A ⟶ Y) : (rankElem x).1 = Y.rank := rfl

/-- The splitting of a power of the generator is an identification. -/
theorem powJoin_generator : ∀ a r : ℕ,
    (powJoin (⟨1⟩ : Presented R) a r).hom =
      eqToHom (by simp only [pow_generator]; exact Presented.ext (Nat.add_comm r a))
  | 0, r => by
    change (λ_ _).inv = _
    rw [leftUnitor_eq, eqToIso.inv]
    rfl
  | a + 1, r => by
    change _ ◁ (powJoin (⟨1⟩ : Presented R) a r).hom ≫ (α_ _ _ _).inv = _
    rw [powJoin_generator a r, associator_eq, eqToIso.inv, whiskerLeft_eqToHom]
    exact eqToHom_trans _ _

/-- The inverse splitting of a power of the generator is an identification. -/
theorem powJoin_generator_inv (a r : ℕ) :
    (powJoin (⟨1⟩ : Presented R) a r).inv =
      eqToHom (by simp only [pow_generator]; exact Presented.ext (Nat.add_comm a r)) := by
  rw [← cancel_epi (powJoin (⟨1⟩ : Presented R) a r).hom, Iso.hom_inv_id, powJoin_generator]
  simp

/-- Whiskering by equal objects gives equal morphisms up to identifications. -/
theorem whisker_congr {L L' X Y M M' : Presented R} (f : X ⟶ Y) (hL : L = L') (hM : M = M') :
    (L ◁ f) ▷ M = eqToHom (by rw [hL, hM]) ≫ (L' ◁ f) ▷ M' ≫ eqToHom (by rw [hL, hM]) := by
  subst hL hM
  simp

/-- Whiskering on the right by equal objects gives equal morphisms up to identifications. -/
theorem whiskerRight_congr {X Y M M' : Presented R} (f : X ⟶ Y) (hM : M = M') :
    f ▷ M = eqToHom (by rw [hM]) ≫ f ▷ M' ≫ eqToHom (by rw [hM]) := by
  subst hM
  simp

/-- Two maps out of a power agree when their targets and values do. -/
theorem powMap_ext {n : ℕ} {f g : PowMap (⟨1⟩ : Presented R) n} (h : f.1 = g.1)
    (h' : f.2 ≫ eqToHom (by rw [h]) = g.2) : f = g := by
  obtain ⟨m, f⟩ := f
  obtain ⟨m', g⟩ := g
  obtain rfl : m = m' := h
  simpa using h'

/-- A morphism placed below `k` factors is the layer with `k` strands on the left. -/
theorem placeMap_powHom {a b : ℕ} (f : (⟨a⟩ : Presented R) ⟶ ⟨b⟩) :
    ∀ (k r n : ℕ) (h : n = k + a + r),
    placeMap k (powHom f) n =
      ⟨k + b + r, eqToHom (by rw [pow_generator, h]; rfl) ≫ ((⟨k⟩ : Presented R) ◁ f) ▷ ⟨r⟩ ≫
        eqToHom (by rw [pow_generator]; rfl)⟩
  | 0, r, n, h => by
    obtain rfl : n = r + a := by omega
    rw [placeMap_zero, headMap_add]
    refine powMap_ext (show r + b = 0 + b + r by omega) ?_
    simp only [atHead, powHom, powJoin_generator, powJoin_generator_inv, comp_whiskerRight,
      eqToHom_whiskerRight]
    change (_ ≫ (_ ≫ f ▷ pow (⟨1⟩ : Presented R) r ≫ _) ≫ _) ≫ _ =
      _ ≫ (𝟙_ (Presented R) ◁ f) ▷ (⟨r⟩ : Presented R) ≫ _
    rw [MonoidalCategory.id_whiskerLeft, comp_whiskerRight, comp_whiskerRight, leftUnitor_eq,
      leftUnitor_eq, eqToIso.hom, eqToIso.inv, eqToHom_whiskerRight, eqToHom_whiskerRight]
    have h' : f ▷ pow (⟨1⟩ : Presented R) r =
        eqToHom (by rw [pow_generator]) ≫ f ▷ (⟨r⟩ : Presented R) ≫
          eqToHom (by rw [pow_generator]) :=
      whiskerRight_congr f (pow_generator r)
    rw [h']
    simp
  | k + 1, r, n, h => by
    obtain rfl : n = k + a + r + 1 := by omega
    rw [placeMap_succ, placeMap_powHom f k r _ rfl]
    refine powMap_ext (show k + b + r + 1 = k + 1 + b + r by omega) ?_
    simp only [PowMap.cons, MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToHom]
    have h1 : (⟨1⟩ : Presented R) ◁ (((⟨k⟩ : Presented R) ◁ f) ▷ ⟨r⟩) =
        eqToHom (by repeat rw [tensorObj_assoc]) ≫
          (((⟨1⟩ : Presented R) ⊗ ⟨k⟩) ◁ f) ▷ ⟨r⟩ ≫ eqToHom (by repeat rw [tensorObj_assoc]) := by
      simp [MonoidalCategory.tensor_whiskerLeft, associator_eq, Presented.Rank.associator_eq]
    rw [h1, whisker_congr f (Presented.ext (Nat.add_comm 1 k) :
      (⟨1⟩ : Presented R) ⊗ ⟨k⟩ = ⟨k + 1⟩) rfl]
    simp [associator_eq, Presented.Rank.associator_eq]
    erw [Category.assoc, Category.assoc, eqToHom_trans]
    rfl

/-- Placing a morphism below `k` factors is composition with the layer. -/
theorem place_rankElem {A : Presented R} {a b : ℕ} (f : (⟨a⟩ : Presented R) ⟶ ⟨b⟩) (k r : ℕ)
    (x : A ⟶ ((⟨k⟩ : Presented R) ⊗ ⟨a⟩) ⊗ ⟨r⟩) :
    place k (powHom f) (rankElem x) = rankElem (x ≫ ((⟨k⟩ : Presented R) ◁ f) ▷ ⟨r⟩) := by
  refine (congrArg (Elem.push (rankElem x).2) (placeMap_powHom f k r _ rfl)).trans ?_
  simp [Elem.push, rankElem]
  rfl

end HandleCalculus.FreeBP
