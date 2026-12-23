import Canon.Lemmas.KhovanovRozansky.LinkCube
import Canon.Lemmas.KhovanovRozansky.Moves.AttachCrossing
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingGlue
import Canon.Lemmas.MatrixFactorization.FamilyHomotopy
import Canon.Lemmas.MatrixFactorization.MatRepBase
import Canon.Lemmas.Soergel.TowerBlocks

/-!
# Models of complexes with attached crossings

Attaching a crossing to a complex `Y` of graded factorizations over the ends of some strands
glues the two terms of the complex of the crossing to `Y`.  Gluing the oriented resolution is,
up to homotopy, a shift of the grading, and gluing the wide edge is the base change along the
representation of the wide edge; the two maps `χ₀`, `χ₁` become the unit and the counit of the
wide edge.  In the language of `Soergel.Letter`, the gluing of the terms of the complex of a
crossing is the composition with the representations of the letter of this crossing
(`attachDictionary`).

Consequently, if `Y` is modelled by the cube of a word of crossings (`TowerModel`), then `Y`
with a crossing attached is modelled by the cube of the longer word (`TowerModel.cons`), and
two complexes modelled by two cubes are equivalent as soon as the cubes are related by the
matrices of a homotopy equivalence (`TowerModel.complexEquiv`).

## Main definitions

* `KhovanovRozansky.attachLetter`: the letter of an attached crossing.
* `KhovanovRozansky.attachDictionary`: the dictionary for attaching a crossing.
* `KhovanovRozansky.TowerModel`: a model of a complex by the cube of a word of crossings.

## Main results

* `KhovanovRozansky.TowerModel.cons`: attaching a crossing to a modelled complex.
* `KhovanovRozansky.TowerModel.complexEquiv`: transfer of a homotopy equivalence from the cubes.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

section Transport

variable {μ lam : Type} [DecidableEq μ] {n : ℕ}

/-- The identification of `glueResolutionOneIso`, with the two incoming variables of the wide
edge given up to equality. -/
noncomputable def glueResolutionOneIso' (k f₀ : μ → lam) (hf₀ : Function.Injective f₀) (p q : μ)
    (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w) (i₃ i₄ : lam) (h₃ : k q = i₃)
    (h₄ : k p = i₄)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) i₃ i₄ = rename f₀ w)
    (j j' : ℤ) (hj : j' = -1 + j) :
    glueFunctor k f₀ hf₀ hB ((resolutionOne n (f₀ p) (f₀ q) i₃ i₄).gradingShift j)
        ⋙ toHmfAll μ n w ≅
      matBaseChangeFunctor (wideRep p q hpq w hw j') n ⋙ toHmfAll μ n w := by
  subst h₃ h₄
  exact glueResolutionOneIso k f₀ hf₀ p q hpq hk hout hkpq w hw hB j j' hj

/-- The identification of `glueResolutionZeroIso`, with the two incoming variables of the
crossing given up to equality. -/
noncomputable def glueResolutionZeroIso' (k f₀ : μ → lam) (hf₀ : Function.Injective f₀)
    (p q : μ) (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (i₃ i₄ : lam) (h₃ : k q = i₃) (h₄ : k p = i₄)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) i₃ i₄ = rename f₀ w)
    (j j' : ℤ) (hj : j' = j) :
    glueFunctor k f₀ hf₀ hB ((resolutionZero n (f₀ p) (f₀ q) i₃ i₄).gradingShift j)
        ⋙ toHmfAll μ n w ≅
      matBaseChangeFunctor (MatRep.one w j') n ⋙ toHmfAll μ n w := by
  subst h₃ h₄
  exact glueResolutionZeroIso k f₀ hf₀ p q hpq hk hout hkpq w hB j j' hj

/-- The square of `glueFunctorMap_chiZeroB_comp_hom`, with the two incoming variables of the
crossing given up to equality. -/
theorem glueFunctorMap_chiZeroB_comp_hom' (k f₀ : μ → lam) (hf₀ : Function.Injective f₀)
    (p q : μ) (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w) (i₃ i₄ : lam) (h₃ : k q = i₃)
    (h₄ : k p = i₄)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) i₃ i₄ = rename f₀ w) (mu : ℤ)
    (N : GradedFactorization μ n w) :
    (toHmfAll μ n w).map
          ((glueFunctorMap k f₀ hf₀ hB (chiZeroB n mu (f₀ p) (f₀ q) i₃ i₄)).app N)
        ≫ (glueResolutionOneIso' k f₀ hf₀ p q hpq hk hout hkpq w hw i₃ i₄ h₃ h₄ hB (-n)
            (-1 + -n) rfl).hom.app N
      = (glueResolutionZeroIso' k f₀ hf₀ p q hpq hk hout hkpq w i₃ i₄ h₃ h₄ hB (1 - n)
            (-1 + -n + 2) (by ring)).hom.app N
        ≫ (toHmfAll μ n w).map (matBaseChangeHom (wideUnit p q hpq w hw (-1 + -n)) N) := by
  subst h₃ h₄
  exact glueFunctorMap_chiZeroB_comp_hom k f₀ hf₀ p q hpq hk hout hkpq w hw hB mu N

/-- The square of `glueFunctorMap_chiOneB_comp_hom`, with the two incoming variables of the
crossing given up to equality. -/
theorem glueFunctorMap_chiOneB_comp_hom' (k f₀ : μ → lam) (hf₀ : Function.Injective f₀)
    (p q : μ) (hpq : p ≠ q) (hk : ∀ m, m ≠ p → m ≠ q → k m = f₀ m)
    (hout : ∀ i, i ∉ Set.range f₀ ↔ i = k p ∨ i = k q) (hkpq : k p ≠ k q)
    (w : MvPolynomial μ ℚ) (hw : rename (Equiv.swap p q) w = w) (i₃ i₄ : lam) (h₃ : k q = i₃)
    (h₄ : k p = i₄)
    (hB : rename k w + crossingPotential n (f₀ p) (f₀ q) i₃ i₄ = rename f₀ w) (l : ℤ)
    (N : GradedFactorization μ n w) :
    (toHmfAll μ n w).map
          ((glueFunctorMap k f₀ hf₀ hB (chiOneB n l (f₀ p) (f₀ q) i₃ i₄)).app N)
        ≫ (glueResolutionZeroIso' k f₀ hf₀ p q hpq hk hout hkpq w i₃ i₄ h₃ h₄ hB (n - 1)
            (-1 + n) (by ring)).hom.app N
      = (glueResolutionOneIso' k f₀ hf₀ p q hpq hk hout hkpq w hw i₃ i₄ h₃ h₄ hB n (-1 + n)
            rfl).hom.app N
        ≫ (toHmfAll μ n w).map (matBaseChangeHom (wideCounit p q hpq w hw (-1 + n)) N) := by
  subst h₃ h₄
  exact glueFunctorMap_chiOneB_comp_hom k f₀ hf₀ p q hpq hk hout hkpq w hw hB l N

end Transport

section Dictionary

variable {m n : ℕ} {a b : Fin m} (hab : a ≠ b) {W : MvPolynomial (Fin m) ℚ}
  (hsw : rename (Equiv.swap a b) W = W)
  (hw : rename (attachMap a b) W
      + crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)
    = rename Sum.inl W)

/-- The letter of a crossing of sign `s` attached at the variables `a`, `b`, with the degrees of
the complex of the crossing: the first generator of the wide edge has the degree `-1 - n` for a
positive crossing and `-1 + n` for a negative one. -/
def attachLetter (n : ℕ) (s : Bool) (a b : Fin m) (hab : a ≠ b) {W : MvPolynomial (Fin m) ℚ}
    (hsw : rename (Equiv.swap a b) W = W) : Soergel.Letter W :=
  ⟨a, b, s, bif s then -1 + -(n : ℤ) else -1 + n, hab, hsw⟩

include hab in
/-- The variables of an attached crossing that are not on the new boundary are its two incoming
variables. -/
theorem notMem_range_inl_iff (i : Fin m ⊕ Fin 2) :
    i ∉ Set.range (Sum.inl : Fin m → Fin m ⊕ Fin 2) ↔
      i = attachMap a b a ∨ i = attachMap a b b := by
  rw [attachMap_left, attachMap_right hab]
  rcases i with x | c
  · simp
  · fin_cases c <;> simp

/-- Gluing a term of the complex of an attached crossing is, up to homotopy and naturally, the
base change along the representation of this term. -/
noncomputable def attachIso : ∀ s b₀ : Bool,
    glueFunctor (attachMap a b) Sum.inl Sum.inl_injective hw
        ((crossingSplitting n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0) s).obj b₀)
      ⋙ toHmfAll (Fin m) n W ≅
    matBaseChangeFunctor ((attachLetter n s a b hab hsw).rep b₀) n ⋙ toHmfAll (Fin m) n W
  | true, false =>
    glueResolutionZeroIso' (attachMap a b) Sum.inl Sum.inl_injective a b hab
      (fun _ ha hb => attachMap_of_ne ha hb) (notMem_range_inl_iff hab)
      (by rw [attachMap_left, attachMap_right hab]; simp) W _ _ (attachMap_right hab)
      (attachMap_left a b) hw (1 - n) (-1 + -n + 2) (by ring)
  | true, true =>
    glueResolutionOneIso' (attachMap a b) Sum.inl Sum.inl_injective a b hab
      (fun _ ha hb => attachMap_of_ne ha hb) (notMem_range_inl_iff hab)
      (by rw [attachMap_left, attachMap_right hab]; simp) W hsw _ _ (attachMap_right hab)
      (attachMap_left a b) hw (-n) (-1 + -n) rfl
  | false, false =>
    glueResolutionOneIso' (attachMap a b) Sum.inl Sum.inl_injective a b hab
      (fun _ ha hb => attachMap_of_ne ha hb) (notMem_range_inl_iff hab)
      (by rw [attachMap_left, attachMap_right hab]; simp) W hsw _ _ (attachMap_right hab)
      (attachMap_left a b) hw n (-1 + n) rfl
  | false, true =>
    glueResolutionZeroIso' (attachMap a b) Sum.inl Sum.inl_injective a b hab
      (fun _ ha hb => attachMap_of_ne ha hb) (notMem_range_inl_iff hab)
      (by rw [attachMap_left, attachMap_right hab]; simp) W _ _ (attachMap_right hab)
      (attachMap_left a b) hw (n - 1) (-1 + n) (by ring)

/-- Under the identifications `attachIso`, the differential of the complex of an attached
crossing is given by the differential of its letter: the unit of the wide edge for a positive
crossing, the counit for a negative one. -/
theorem attachIso_mat (s b₀ b₀' : Bool) (N : GradedFactorization (Fin m) n W) :
    (toHmfAll (Fin m) n W).map ((glueFunctorMap (attachMap a b) Sum.inl Sum.inl_injective hw
          ((crossingSplitting n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0) s).mat
            b₀ b₀')).app N) ≫
        (attachIso hab hsw hw s b₀').hom.app N =
      (attachIso hab hsw hw s b₀).hom.app N ≫
        (toHmfAll (Fin m) n W).map
          (matBaseChangeHom ((attachLetter n s a b hab hsw).D b₀ b₀') N) := by
  by_cases hb : b₀ = false ∧ b₀' = true
  · obtain ⟨rfl, rfl⟩ := hb
    cases s
    · exact (congrArg (fun ψ => (toHmfAll (Fin m) n W).map ((glueFunctorMap (attachMap a b)
          Sum.inl Sum.inl_injective hw ψ).app N) ≫ _) (crossingSplitting_false_mat n _ _ _ _)).trans
        (glueFunctorMap_chiOneB_comp_hom' (attachMap a b) Sum.inl Sum.inl_injective a b hab
          (fun _ ha hb => attachMap_of_ne ha hb) (notMem_range_inl_iff hab)
          (by rw [attachMap_left, attachMap_right hab]; simp) W hsw _ _ (attachMap_right hab)
          (attachMap_left a b) hw 0 N)
    · exact (congrArg (fun ψ => (toHmfAll (Fin m) n W).map ((glueFunctorMap (attachMap a b)
          Sum.inl Sum.inl_injective hw ψ).app N) ≫ _) (crossingSplitting_true_mat n _ _ _ _)).trans
        (glueFunctorMap_chiZeroB_comp_hom' (attachMap a b) Sum.inl Sum.inl_injective a b hab
          (fun _ ha hb => attachMap_of_ne ha hb) (notMem_range_inl_iff hab)
          (by rw [attachMap_left, attachMap_right hab]; simp) W hsw _ _ (attachMap_right hab)
          (attachMap_left a b) hw 0 N)
  · have e1 : (toHmfAll (Fin m) n W).map ((glueFunctorMap (attachMap a b) Sum.inl
        Sum.inl_injective hw
        ((crossingSplitting n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0) s).mat
          b₀ b₀')).app N) = 0 := by
      rw [crossingSplitting_mat_of_ne _ _ _ _ _ _ hb, glueFunctorMap_zero_app, Functor.map_zero]
    have e2 : (toHmfAll (Fin m) n W).map
        (matBaseChangeHom ((attachLetter n s a b hab hsw).D b₀ b₀') N) = 0 := by
      rw [Soergel.Letter.D_eq_zero _ hb, matBaseChangeHom_zero, Functor.map_zero]
    exact (congrArg (· ≫ _) e1).trans (Limits.zero_comp.trans
      (Limits.comp_zero.symm.trans (congrArg (_ ≫ ·) e2.symm)))

variable {ι₀ : Type} {w₀ : MvPolynomial ι₀ ℚ} (X : GradedFactorization ι₀ n w₀)

/-- The dictionary for attaching a crossing of sign `s` at the variables `a`, `b`, between the
base changes of a graded factorization `X`: composition with the representations of the letter
of the crossing, and the homomorphisms induced by its differential. -/
noncomputable def attachDictionary (s : Bool) :
    GlueDictionary (crossingSplitting n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0) s)
      (attachMap a b) Sum.inl Sum.inl_injective hw (repHmfFunctor X W) (repHmfFunctor X W) :=
  GlueDictionary.ofRep _ _ _ _ hw X (attachLetter n s a b hab hsw).rep
    (attachLetter n s a b hab hsw).D (attachIso hab hsw hw s) (attachIso_mat hab hsw hw s)

end Dictionary

section Tower

variable {m n : ℕ} {W : MvPolynomial (Fin m) ℚ} (X : GradedFactorization (Fin m) n W)

/-- The splitting of a split complex with a crossing attached: by the pairs of a summand of the
complex and a term of the complex of the crossing. -/
noncomputable def _root_.MatrixFactorization.Splitting.attach {κ : Type} [DecidableEq κ]
    {a b : κ} {w : MvPolynomial κ ℚ}
    (hw : rename (attachMap a b) w
        + crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)
      = rename Sum.inl w)
    {Y : CochainComplex (GradedFactorization κ n w) ℤ} {T : Type} [Fintype T]
    (S : Splitting Y T) (s : Bool) :
    Splitting (attach n s a b hw Y) (T × Bool) :=
  S.glueComplex (crossingSplitting n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0) s)
    (attachMap a b) Sum.inl Sum.inl_injective hw

/-- A model of a complex `Y` by the cube of a word of crossings, through the base changes of a
graded factorization `X`: a splitting of `Y` by the vertices of the cube, with the degrees of
the cube, whose summands are the base changes of `X` along the representations at the vertices
and whose differential is given by the differential of the cube. -/
structure TowerModel (w : List (Soergel.Letter W))
    (Y : CochainComplex (GradedFactorization (Fin m) n W) ℤ) where
  /-- the splitting of the complex by the vertices of the cube -/
  splitting : Splitting Y (Soergel.towerVtx w)
  /-- the degrees of the summands are the degrees of the vertices -/
  deg_eq : ∀ t, splitting.deg t = Soergel.cubeDeg w t
  /-- the summands are the base changes along the representations at the vertices -/
  iso : ∀ t, (splitting.map (toHmfAll (Fin m) n W)).obj t ≅
    (repHmfFunctor X W).obj (Soergel.towerRep w t)
  /-- the matrix of the differential is given by the differential of the cube -/
  iso_mat : ∀ t t', (splitting.map (toHmfAll (Fin m) n W)).mat t t' ≫ (iso t').hom =
    (iso t).hom ≫ (repHmfFunctor X W).map (Soergel.cubeD w t t')

namespace TowerModel

variable {X} {w w' : List (Soergel.Letter W)}
  {Y Y' : CochainComplex (GradedFactorization (Fin m) n W) ℤ}

/-- The model of the split complex underlying a model by the cube of a word. -/
noncomputable def toModel (M : TowerModel X w Y) :
    (M.splitting.map (toHmfAll (Fin m) n W)).Model (repHmfFunctor X W) where
  obj := Soergel.towerRep w
  D := Soergel.cubeD w
  iso := M.iso
  iso_mat := M.iso_mat

variable (X) in
/-- The complex that consists of `X` alone is modelled by the cube of the empty word. -/
noncomputable def nil : TowerModel X ([] : List (Soergel.Letter W))
    ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj X) where
  splitting := Splitting.single X 0
  deg_eq _ := rfl
  iso := (Splitting.Model.ofSingle X 0).iso
  iso_mat := (Splitting.Model.ofSingle X 0).iso_mat

variable (M : TowerModel X w Y) (s : Bool) {a b : Fin m} (hab : a ≠ b)
  (hsw : rename (Equiv.swap a b) W = W)
  (hw : rename (attachMap a b) W
      + crossingPotential n (Sum.inl a) (Sum.inl b) (Sum.inr 1) (Sum.inr 0)
    = rename Sum.inl W)

/-- The differential of the model of a complex with a crossing attached is the differential of
the cube of the longer word. -/
theorem glue_D (t t' : Soergel.towerVtx w × Bool) :
    (M.toModel.glue (attachDictionary hab hsw hw X s)).D t t' =
      Soergel.cubeD (attachLetter n s a b hab hsw :: w) t t' := by
  show _ + ((M.splitting.deg t.1).negOnePow : ℤ) • _ =
    Soergel.cubeD (attachLetter n s a b hab hsw :: w) t t'
  rw [M.deg_eq t.1]
  rfl

/-- **Attaching a crossing to a modelled complex.**  If `Y` is modelled by the cube of a word,
the complex `Y` with a crossing attached is modelled by the cube of the word with the letter of
this crossing added. -/
noncomputable def cons :
    TowerModel X (attachLetter n s a b hab hsw :: w) (attach n s a b hw Y) where
  splitting := M.splitting.attach hw s
  deg_eq t := congrArg₂ (· + ·) (M.deg_eq t.1) (crossingSplitting_deg n _ _ _ _ s t.2)
  iso t := (M.toModel.glue (attachDictionary hab hsw hw X s)).iso t
  iso_mat t t' := ((M.toModel.glue (attachDictionary hab hsw hw X s)).iso_mat t t').trans
    (congrArg (fun D => _ ≫ (repHmfFunctor X W).map D) (M.glue_D s hab hsw hw t t'))

/-- **Transfer from the cubes.**  Two complexes modelled by the cubes of two words, through the
base changes of one graded factorization, are equivalent as soon as the cubes are related by
the matrices of a homotopy equivalence. -/
theorem complexEquiv (M : TowerModel X w Y) (M' : TowerModel X w' Y')
    (h : Nonempty (FamilyHtpy (Soergel.towerRep w) (Soergel.cubeDeg w) (Soergel.cubeD w)
      (Soergel.towerRep w') (Soergel.cubeDeg w') (Soergel.cubeD w'))) :
    ComplexEquiv Y Y' := by
  obtain ⟨h⟩ := h
  exact complexEquiv_iff_nonempty_homotopyEquiv.mpr
    (M.toModel.nonempty_homotopyEquiv_of_familyHtpy M'.toModel
      (h.congr 0 (fun t => (M.deg_eq t).trans (add_zero _).symm)
        (fun t => (M'.deg_eq t).trans (add_zero _).symm) (fun _ _ => rfl) (fun _ _ => rfl)))

end TowerModel

end Tower

end KhovanovRozansky
