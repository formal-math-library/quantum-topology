/-
The entries of monomial matrices.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.MonomialCells

/-!
# Entries of monomial matrices

## Main definitions

* `Monomial.IsEntry i m x`: the entry of the matrix `m` in row `i` is `x`.
* `Monomial.IsEntryHom i F f`, `Monomial.IsEntryTwo i Θ θ`: the same for 1- and 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories.Monomial

variable {k : Type w} [Field k] {ι : Type} [Finite ι] {S : Submonoid (Function.End ι)}
  {D : LinearGrayCat.{w, u} k ι}

/-- The entry of a matrix in row `i` is `x`. -/
inductive IsEntry (i : ι) : matrices S D → ∀ {j : ι}, D.hom i j → Prop
  | mk {σ : S} (a : ∀ l, D.hom l (σ.1 l)) : IsEntry i ⟨σ, a⟩ (a i)

/-- The entry of a 1-morphism of matrices in row `i` is `f`. -/
inductive IsEntryHom (i : ι) : ∀ {m m' : matrices S D} {j : ι} {x x' : D.hom i j}, (m ⟶ m') →
    (x ⟶ x') → Prop
  | mk {σ : S} {a b : ∀ l, D.hom l (σ.1 l)} (F : ∀ l, a l ⟶ b l) :
    IsEntryHom i (hom (S := S) F) (F i)

/-- The entry of a 2-morphism of matrices in row `i` is `θ`. -/
inductive IsEntryTwo (i : ι) : ∀ {m m' : matrices S D} {F G : m ⟶ m'} {j : ι} {x x' : D.hom i j}
    {f g : x ⟶ x'}, (F ⟶ G) → (f ⟶ g) → Prop
  | mk {σ : S} {a b : ∀ l, D.hom l (σ.1 l)} {F G : ∀ l, a l ⟶ b l} (Θ : ∀ l, F l ⟶ G l) :
    IsEntryTwo i (twoHom (S := S) Θ) (Θ i)

variable {i j l : ι}

/-! ### 1-morphisms -/

section

variable {m m' m'' n n' : matrices S D} {x x' x'' : D.hom i j} {y y' : D.hom j l}

/-- The shape of a matrix with a given entry. -/
theorem IsEntry.apply_eq (h : IsEntry i m x) : m.1.1 i = j := by
  cases h
  rfl

/-- The entry in a given row is unique. -/
theorem IsEntry.eq {σ : S} {a : ∀ l, D.hom l (σ.1 l)} {x : D.hom i (σ.1 i)}
    (h : IsEntry i (⟨σ, a⟩ : matrices S D) x) : x = a i := by
  cases h
  rfl

/-- Entries of products of matrices. -/
theorem IsEntry.tensor (h : IsEntry i m x) (h' : IsEntry j n y) :
    IsEntry i (tensor m n) (D.tensor x y) := by
  cases h
  cases h'
  exact .mk _

/-- Entries of identities. -/
theorem IsEntry.id (h : IsEntry i m x) : IsEntryHom i (𝟙 m) (𝟙 x) := by
  cases h
  exact .mk _

/-- Entries of composites. -/
theorem IsEntryHom.comp {F : m ⟶ m'} {G : m' ⟶ m''} {f : x ⟶ x'} {g : x' ⟶ x''}
    (h : IsEntryHom i F f) (h' : IsEntryHom i G g) : IsEntryHom i (F ≫ G) (f ≫ g) := by
  cases h
  cases h'
  exact .mk _

/-- Entries of products with a matrix on the left. -/
theorem IsEntryHom.left {F : n ⟶ n'} {f : y ⟶ y'} (h : IsEntry i m x) (h' : IsEntryHom j F f) :
    IsEntryHom i (((left m).map _ _).obj F) (((D.left x).map _ _).obj f) := by
  cases h
  cases h'
  exact .mk _

/-- Entries of products with a matrix on the right. -/
theorem IsEntryHom.right {F : m ⟶ m'} {f : x ⟶ x'} (h : IsEntry j n y) (h' : IsEntryHom i F f) :
    IsEntryHom i (((right n).map _ _).obj F) (((D.right y).map _ _).obj f) := by
  cases h'
  cases h
  exact .mk _

end

/-! ### 2-morphisms -/

section

variable {m m' m'' n n' : matrices S D} {F G H : m ⟶ m'} {F' G' : m' ⟶ m''} {x x' x'' : D.hom i j}
  {y y' : D.hom j l} {f g h : x ⟶ x'} {f' g' : x' ⟶ x''} {Θ Θ' : F ⟶ G} {θ θ' : f ⟶ g}

/-- Entries of sums. -/
theorem IsEntryTwo.add (h₁ : IsEntryTwo i Θ θ) (h₂ : IsEntryTwo i Θ' θ') :
    IsEntryTwo i (Θ + Θ') (θ + θ') := by
  cases h₁
  cases h₂
  exact .mk _

/-- Entries of differences. -/
theorem IsEntryTwo.sub (h₁ : IsEntryTwo i Θ θ) (h₂ : IsEntryTwo i Θ' θ') :
    IsEntryTwo i (Θ - Θ') (θ - θ') := by
  cases h₁
  cases h₂
  exact .mk _

/-- Entries of multiples. -/
theorem IsEntryTwo.smul (c : k) (h₁ : IsEntryTwo i Θ θ) : IsEntryTwo i (c • Θ) (c • θ) := by
  cases h₁
  exact .mk _

/-- Entries of identities of 1-morphisms. -/
theorem IsEntryHom.id (h₁ : IsEntryHom i F f) : IsEntryTwo i (𝟙 F) (𝟙 f) := by
  cases h₁
  exact .mk _

/-- Every 2-morphism of entries is the entry of a 2-morphism. -/
theorem IsEntryHom.exists_two [DecidableEq ι] (h₁ : IsEntryHom i F f) (h₂ : IsEntryHom i G g)
    (θ : f ⟶ g) : ∃ Θ : F ⟶ G, IsEntryTwo i Θ θ := by
  cases h₁ with
  | mk F =>
    cases h₂ with
    | mk G =>
      have h := IsEntryTwo.mk (S := S) (i := i) (F := F) (G := G) (Pi.single i θ)
      rw [Pi.single_eq_same] at h
      exact ⟨_, h⟩

/-- Every 2-morphism between 1-morphisms that have entries has one. -/
theorem IsEntryHom.exists_entry (h₁ : IsEntryHom i F f) (h₂ : IsEntryHom i G g) (Θ : F ⟶ G) :
    ∃ θ : f ⟶ g, IsEntryTwo i Θ θ := by
  cases h₁
  cases h₂
  exact ⟨_, .mk Θ⟩

/-- Entries do not depend on the name of the source of an isomorphism. -/
theorem IsEntryTwo.eqToIso_trans (e : F = G) {κ : G ≅ H} (h : IsEntryTwo i κ.hom θ) :
    IsEntryTwo i (eqToIso e ≪≫ κ).hom θ := by
  subst e
  simpa using h

/-- Entries do not depend on the name of the target of an isomorphism. -/
theorem IsEntryTwo.trans_eqToIso {κ : F ≅ G} (e : G = H) (h : IsEntryTwo i κ.hom θ) :
    IsEntryTwo i (κ ≪≫ eqToIso e).hom θ := by
  subst e
  simpa using h

/-- Entries of vertical composites. -/
theorem IsEntryTwo.comp {Λ : G ⟶ H} {κ : g ⟶ h} (h₁ : IsEntryTwo i Θ θ) (h₂ : IsEntryTwo i Λ κ) :
    IsEntryTwo i (Θ ≫ Λ) (θ ≫ κ) := by
  cases h₁
  cases h₂
  exact .mk _

/-- Entries of whiskerings on the left. -/
theorem IsEntryTwo.whiskerLeft {Λ : F' ⟶ G'} {κ : f' ⟶ g'} (h₁ : IsEntryHom i F f)
    (h₂ : IsEntryTwo i Λ κ) : IsEntryTwo i (F ◁ Λ) (f ◁ κ) := by
  cases h₁
  cases h₂
  exact .mk _

/-- Entries of whiskerings on the right. -/
theorem IsEntryTwo.whiskerRight (h₁ : IsEntryTwo i Θ θ) (h₂ : IsEntryHom i F' f') :
    IsEntryTwo i (Θ ▷ F') (θ ▷ f') := by
  cases h₁
  cases h₂
  exact .mk _

/-- Entries of products of 2-morphisms with a matrix on the left. -/
theorem IsEntryTwo.left {K L : n ⟶ n'} {p q : y ⟶ y'} {Λ : K ⟶ L} {κ : p ⟶ q} (h₁ : IsEntry i m x)
    (h₂ : IsEntryTwo j Λ κ) :
    IsEntryTwo i (((Monomial.left m).map _ _).map Λ) (((D.left x).map _ _).map κ) := by
  cases h₁
  cases h₂
  exact .mk _

/-- Entries of products of 2-morphisms with a matrix on the right. -/
theorem IsEntryTwo.right (h₁ : IsEntry j n y) (h₂ : IsEntryTwo i Θ θ) :
    IsEntryTwo i (((Monomial.right n).map _ _).map Θ) (((D.right y).map _ _).map θ) := by
  cases h₂
  cases h₁
  exact .mk _

/-- Entries of interchanges. -/
theorem IsEntryTwo.interchange {K : n ⟶ n'} {p : y ⟶ y'} (h₁ : IsEntryHom i F f)
    (h₂ : IsEntryHom j K p) : IsEntryTwo i (interchange F K).hom (D.interchange f p).hom := by
  cases h₁
  cases h₂
  exact .mk _

end

/-! ### Strict functors -/

section

variable {D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D') {m m' : matrices S D} {F G : m ⟶ m'}
  {x x' : D.hom i j} {f g : x ⟶ x'} {Θ : F ⟶ G} {θ : f ⟶ g}

/-- Entries of images of matrices. -/
theorem IsEntry.map (h : IsEntry i m x) : IsEntry i (mapObj Φ m) (Φ.obj i j x) := by
  cases h
  exact .mk _

/-- Entries of images of 1-morphisms. -/
theorem IsEntryHom.map (h : IsEntryHom i F f) :
    IsEntryHom i (((Monomial.map Φ).map _ _).obj F) (((Φ.fn i j).map _ _).obj f) := by
  cases h
  exact .mk _

/-- Entries of images of 2-morphisms. -/
theorem IsEntryTwo.map (h : IsEntryTwo i Θ θ) :
    IsEntryTwo i (((Monomial.map Φ).map _ _).map Θ) (((Φ.fn i j).map _ _).map θ) := by
  cases h
  exact .mk _

end

end FurtherProofs.GrayCategories.Monomial
