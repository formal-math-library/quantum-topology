/-
Homotopy equivalences of disoriented complexes from matrices on all states.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RetractForm
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.EntryEquivalence
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.OutsideEntries

/-!
# Homotopy equivalences from matrices on all states

The entries of a chain map between the complexes of two diagrams form one matrix between all their
states, and so do the edges of a cube.  A matrix that inverts that of a chain map up to a null
homotopic one makes it a homotopy equivalence; it need not respect the heights of the states, as
its part between states of one height does the same.

## Main definitions and results

* `ClarkMorrisonWalker.statesObject`, `ClarkMorrisonWalker.statesDiff`,
  `ClarkMorrisonWalker.statesHom`: all states as one object, the edges of the cube and the entries
  of a chain map as matrices.
* `ClarkMorrisonWalker.ofShift`: the part of a matrix that raises a degree by a number.
* `ClarkMorrisonWalker.exists_homotopyEquiv_of_matrix`: the equivalence.
-/

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan CategoryTheory Diagram.PD

section Degree

variable {C : Type*} [Category C] [Preadditive C] {M N K : Mat_ C}

/-- The part of a matrix between summands whose degrees differ by `n`. -/
def ofShift (a : M.ι → ℤ) (b : N.ι → ℤ) (n : ℤ) (f : M ⟶ N) : M ⟶ N :=
  fun i j => if b j = a i + n then f i j else 0

variable {a : M.ι → ℤ} {b : N.ι → ℤ} {c : K.ι → ℤ} {m n k : ℤ}

/-- The part of a composite with a homogeneous matrix. -/
theorem ofShift_comp (hk : m + n = k) (f : M ⟶ N) {g : N ⟶ K} (hg : ofShift b c n g = g) :
    ofShift a c k (f ≫ g) = ofShift a b m f ≫ g := by
  ext i l
  have h : ∀ j, c l ≠ b j + n → g j l = 0 := fun j h =>
    (congrFun (congrFun hg j) l).symm.trans (if_neg h)
  simp only [ofShift, Mat_.comp_apply]
  split_ifs with hl
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · rw [h j (by omega), Limits.comp_zero, Limits.comp_zero]
  · refine (Finset.sum_eq_zero fun j _ => ?_).symm
    split_ifs with hj
    · rw [h j (by omega), Limits.comp_zero]
    · exact Limits.zero_comp

/-- The part of the composite of a homogeneous matrix with another. -/
theorem comp_ofShift (hk : m + n = k) {f : M ⟶ N} (hf : ofShift a b m f = f) (g : N ⟶ K) :
    ofShift a c k (f ≫ g) = f ≫ ofShift b c n g := by
  ext i l
  have h : ∀ j, b j ≠ a i + m → f i j = 0 := fun j h =>
    (congrFun (congrFun hf i) j).symm.trans (if_neg h)
  simp only [ofShift, Mat_.comp_apply]
  split_ifs with hl
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rfl
    · rw [h j (by omega), Limits.zero_comp, Limits.zero_comp]
  · refine (Finset.sum_eq_zero fun j _ => ?_).symm
    split_ifs with hj
    · rw [h j (by omega), Limits.zero_comp]
    · exact Limits.comp_zero

theorem ofShift_add (f g : M ⟶ N) : ofShift a b n (f + g) = ofShift a b n f + ofShift a b n g := by
  ext i j
  simp only [ofShift, Mat_.add_apply]
  split_ifs <;> simp

end Degree

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}

variable (R ω X) in
/-- All states of a diagram, as one object. -/
abbrev statesObject : Mat_ (DisCob R ω) := .mk (Fin X.numCrossings → Bool) (stateObject R ω X)

variable (R ω X) in
/-- The differential between all states of a diagram. -/
abbrev statesDiff : statesObject R ω X ⟶ statesObject R ω X := X.toCode.1.edgeMap X.toCode.2 R ω

/-- The entries of a chain map between all states. -/
abbrev statesHom (f : recordComplex R ω X ⟶ recordComplex R ω Y) :
    statesObject R ω X ⟶ statesObject R ω Y := chainEntry f

/-- The heights of the states. -/
abbrev height (X : OrientedTangleDiagram []) : (Fin X.numCrossings → Bool) → ℤ :=
  X.toCode.1.stateHeight X.toCode.2

/-- A chain map keeps the height. -/
theorem ofShift_statesHom (f : recordComplex R ω X ⟶ recordComplex R ω Y) :
    ofShift (height X) (height Y) 0 (statesHom f) = statesHom f := by
  ext s t
  exact ite_eq_left_iff.2 fun h =>
    (chainEntry_eq_zero f fun e => h (e.trans (add_zero _).symm)).symm

/-- The differential raises the height by one. -/
theorem ofShift_statesDiff :
    ofShift (height X) (height X) 1 (statesDiff R ω X) = statesDiff R ω X := by
  ext s t
  exact ite_eq_left_iff.2 fun h => (FurtherTheory.OutsideEntries.edgeMap_eq_zero_of_height h).symm

/-- The differential between all states has square zero. -/
theorem statesDiff_comp_statesDiff : statesDiff R ω X ≫ statesDiff R ω X = 0 := by
  have edge := fun s t => FurtherTheory.OutsideEntries.edgeMap_eq_zero_of_height
    (R := R) (ω := ω) (o := X.toCode.2) (s := s) (t := t)
  ext s u
  by_cases hu : height X u = height X s + 1 + 1
  · refine Eq.trans ?_ (congrFun (congrFun (X.toCode.1.cubeDifferential_comp X.toCode.2 R ω
      (height X s)) ⟨s, rfl⟩) ⟨u, hu⟩)
    exact (sum_layer (P := fun t => height X t = height X s + 1)
      (fun t => statesDiff R ω X s t ≫ statesDiff R ω X t u) fun t ht =>
        (congrArg (· ≫ _) (edge s t ht)).trans Limits.zero_comp).symm
  · refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : height X t = height X s + 1
    · exact (congrArg (_ ≫ ·) (edge t u fun e => hu (e.trans (congrArg (· + 1) ht)))).trans
        Limits.comp_zero
    · exact (congrArg (· ≫ _) (edge s t ht)).trans Limits.zero_comp

/-- A chain map commutes with the differentials between all states. -/
theorem statesHom_comp_statesDiff (f : recordComplex R ω X ⟶ recordComplex R ω Y) :
    statesHom f ≫ statesDiff R ω Y = statesDiff R ω X ≫ statesHom f :=
  Mat_.hom_ext _ _ (FurtherTheory.OutsideEntries.sum_chainEntry_comp_edgeMap f)

theorem statesHom_id : statesHom (𝟙 (recordComplex R ω X)) = 𝟙 _ := by
  ext a b
  by_cases h : a = b
  · subst h
    exact (chainEntry_id_self a).trans (Mat_.id_apply_self (statesObject R ω X) a).symm
  · exact (chainEntry_id_of_ne h).trans (Mat_.id_apply_of_ne (statesObject R ω X) a b h).symm

theorem statesHom_comp {Z : OrientedTangleDiagram []}
    (f : recordComplex R ω X ⟶ recordComplex R ω Y)
    (g : recordComplex R ω Y ⟶ recordComplex R ω Z) :
    statesHom (f ≫ g) = statesHom f ≫ statesHom g :=
  Mat_.hom_ext _ _ (chainEntry_comp_eq_sum f g)

/-- A chain map is given by its entries. -/
theorem eq_of_statesHom_eq {φ ψ : recordComplex R ω X ⟶ recordComplex R ω Y}
    (h : statesHom φ = statesHom ψ) : φ = ψ := by
  ext r s t
  exact (chainEntry_eq_f φ s t).symm.trans
    ((congrFun (congrFun h s.1) t.1).trans (chainEntry_eq_f ψ s t))

/-- A matrix that differs from the identity by a null homotopic one has, between states of one
height, the entries of a chain map homotopic to the identity. -/
theorem isHomotopicToId_of_add_eq {r s : statesObject R ω X ⟶ statesObject R ω X}
    (h : r + (statesDiff R ω X ≫ s + s ≫ statesDiff R ω X) = 𝟙 _) :
    IsHomotopicToId X (ofShift (height X) (height X) 0 r) := by
  let H := ofShift (height X) (height X) (-1) s
  obtain ⟨ρ, hρ, e⟩ := exists_hom_homotopic_id H fun a b hab =>
    if_neg fun e => hab (eq_add_neg_iff_add_eq.1 e)
  refine ⟨ρ, hρ, fun a b => (e a b).trans (congrFun (congrFun (show statesHom (𝟙 _) -
    (statesDiff R ω X ≫ H + H ≫ statesDiff R ω X) = ofShift (height X) (height X) 0 r from ?_) a)
      b)⟩
  rw [← comp_ofShift (add_neg_cancel 1) ofShift_statesDiff s,
    ← ofShift_comp (neg_add_cancel 1) s ofShift_statesDiff, ← ofShift_add, sub_eq_iff_eq_add,
    ← ofShift_add, h, ← statesHom_id, ofShift_statesHom]

/-- **A chain map with a matrix that inverts it up to homotopy is a homotopy equivalence**. -/
theorem exists_homotopyEquiv_of_matrix (f : recordComplex R ω X ⟶ recordComplex R ω Y)
    {χ : statesObject R ω Y ⟶ statesObject R ω X} (h : statesHom f ≫ χ ≫ statesHom f = statesHom f)
    (hX : IsHomotopicToId X (ofShift (height X) (height X) 0 (statesHom f ≫ χ)))
    (hY : IsHomotopicToId Y (ofShift (height Y) (height Y) 0 (χ ≫ statesHom f))) :
    ∃ e : HomotopyEquiv (recordComplex R ω X) (recordComplex R ω Y), e.hom = f := by
  obtain ⟨ρ, ⟨hρ⟩, eX⟩ := hX
  obtain ⟨ψ, ⟨hψ⟩, eY⟩ := hY
  let F := statesHom f
  let χ₀ := ofShift (height Y) (height X) 0 χ
  have hF : ofShift (height X) (height Y) 0 F = F := ofShift_statesHom f
  have e₁ : statesHom ρ = F ≫ χ₀ :=
    (Mat_.hom_ext _ _ eX).trans (comp_ofShift (zero_add 0) hF χ)
  have e₂ : statesHom ψ = χ₀ ≫ F :=
    (Mat_.hom_ext _ _ eY).trans (ofShift_comp (zero_add 0) χ hF)
  have e₃ : F ≫ χ₀ ≫ F = F := by
    rw [← ofShift_comp (zero_add 0) χ hF, ← comp_ofShift (zero_add 0) hF, h, hF]
  refine exists_homotopyEquiv_of_entries f hρ hψ (χ₀ ≫ F ≫ χ₀) (fun b b' => ?_) (fun a a' => ?_)
    fun b a => ?_
  · exact congrFun (congrFun (show (χ₀ ≫ F ≫ χ₀) ≫ F = statesHom ψ by
      rw [e₂, Category.assoc, Category.assoc, e₃]) b) b'
  · exact congrFun (congrFun (show statesHom ρ ≫ F ≫ χ₀ ≫ F ≫ χ₀ = statesHom ρ by
      rw [e₁]; simp only [Category.assoc, reassoc_of% e₃]) a) a'
  · exact congrFun (congrFun (show (χ₀ ≫ F ≫ χ₀) ≫ statesHom ρ = χ₀ ≫ F ≫ χ₀ by
      rw [e₁]; simp only [Category.assoc, reassoc_of% e₃]) b) a

end ClarkMorrisonWalker
