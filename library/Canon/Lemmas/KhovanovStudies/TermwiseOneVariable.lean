/-
In one variable a functor applied term by term is the induced functor of homotopy categories.
-/
import Canon.FoamCategories.Kirby.BandSum.ComplexColour
import Mathlib.Algebra.Homology.HomotopyCategory

/-!
# One complex, applied term by term

An additive functor `F` of shifted tensor powers extends to formal sums by matrices, and from
there to complexes up to homotopy.  A functor that applies `F` term by term to one complex is
this extension: the cabling operation between homotopy categories of complexes.

## Main results

* `KhovanovStudies.Termwise.nonempty_iso_mapHomotopyCategory`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat

namespace KhovanovStudies.Termwise

variable {k : Type} [CommRing k]

/-- The projection of tuples of shifted tensor powers of length one. -/
abbrev only : (Fin 1 → ShiftedDottedTL k) ⥤ ShiftedDottedTL k :=
  Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0

variable {X Y : Fin 1 → ComplexColour k}

/-- With one complex, the degree of a place is the total degree. -/
theorem degree_eq {n : ℤ} (z : TermIndex X n) : ((z.1 0).1 : ℤ) = n :=
  (Fin.sum_univ_one _).symm.trans z.2

/-- The inclusion of the places of degree `n` in the term of the complex there. -/
def intoTerm (X : Fin 1 → ComplexColour k) (n : ℤ) :
    termObj only X n ⟶ (X 0).obj.as.X n := fun z a =>
  (eqToHom (congrArg (X 0).obj.as.X (degree_eq z)) :
    (X 0).obj.as.X (z.1 0).1 ⟶ (X 0).obj.as.X n) (z.1 0).2 a

/-- The term of the complex in degree `n` as the sum of its places. -/
def fromTerm (X : Fin 1 → ComplexColour k) (n : ℤ) :
    (X 0).obj.as.X n ⟶ termObj only X n := fun a z =>
  (eqToHom (congrArg (X 0).obj.as.X (degree_eq z).symm) :
    (X 0).obj.as.X n ⟶ (X 0).obj.as.X (z.1 0).1) a (z.1 0).2

/-- The entries of a map of terms read at places. -/
theorem intoTerm_comp_fromTerm_apply {n m : ℤ}
    (G : (X 0).obj.as.X n ⟶ (Y 0).obj.as.X m) (z : TermIndex X n) (w : TermIndex Y m) :
    (intoTerm X n ≫ G ≫ fromTerm Y m) z w =
      ((eqToHom (congrArg (X 0).obj.as.X (degree_eq z)) :
        (X 0).obj.as.X (z.1 0).1 ⟶ (X 0).obj.as.X n) ≫ G ≫
        (eqToHom (congrArg (Y 0).obj.as.X (degree_eq w).symm) :
          (Y 0).obj.as.X m ⟶ (Y 0).obj.as.X (w.1 0).1)) (z.1 0).2 (w.1 0).2 :=
  rfl

/-- The place of a summand of a nonzero term. -/
def placeOf (X : Fin 1 → ComplexColour k) {n : ℤ} (hn : ¬ IsZero ((X 0).obj.as.X n))
    (a : ((X 0).obj.as.X n).ι) : TermIndex X n :=
  ⟨fun j => match j with | ⟨0, _⟩ => ⟨⟨n, hn⟩, a⟩, Fin.sum_univ_one _⟩

theorem placeOf_bijective (X : Fin 1 → ComplexColour k) {n : ℤ}
    (hn : ¬ IsZero ((X 0).obj.as.X n)) : Function.Bijective (placeOf X hn) := by
  constructor
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj_iff.1 (congrArg (fun z : TermIndex X n => z.1 0) h)).2
  · intro z
    obtain ⟨p, hp, a, hz⟩ : ∃ (p : ℤ) (hp : ¬ IsZero ((X 0).obj.as.X p))
        (a : ((X 0).obj.as.X p).ι), z.1 0 = ⟨⟨p, hp⟩, a⟩ := ⟨_, _, _, rfl⟩
    obtain rfl : p = n := by rw [← degree_eq z, hz]
    exact ⟨a, Subtype.ext (funext fun j => by rw [Subsingleton.elim j 0, hz]; rfl)⟩

/-- The term of one complex is the sum of its places. -/
def termIso (X : Fin 1 → ComplexColour k) (n : ℤ) :
    termObj only X n ≅ (X 0).obj.as.X n where
  hom := intoTerm X n
  inv := fromTerm X n
  hom_inv_id := by
    have h : intoTerm X n ≫ fromTerm X n = intoTerm X n ≫ 𝟙 _ ≫ fromTerm X n := by
      rw [Category.id_comp]
    rw [h]
    refine Mat_.hom_ext _ _ fun z w => (intoTerm_comp_fromTerm_apply _ z w).trans ?_
    rw [Category.id_comp, eqToHom_trans]
    by_cases hzw : z = w
    · subst hzw
      rw [eqToHom_refl]
      exact (Mat_.id_apply_self _ _).trans (Mat_.id_apply_self (termObj only X n) z).symm
    · refine Eq.trans ?_ (Mat_.id_apply_of_ne (termObj only X n) z w hzw).symm
      have key : ∀ (a b : Σ p : {p : ℤ // ¬ IsZero ((X 0).obj.as.X p)}, ((X 0).obj.as.X p).ι)
          (e : (X 0).obj.as.X a.1 = (X 0).obj.as.X b.1), (a.1 : ℤ) = b.1 → a ≠ b →
          (eqToHom e : (X 0).obj.as.X a.1 ⟶ (X 0).obj.as.X b.1) a.2 b.2 = 0 := by
        rintro ⟨⟨p, hp⟩, a⟩ ⟨⟨q, hq⟩, b⟩ e (rfl : p = q) hab
        exact Mat_.id_apply_of_ne _ a b fun h => hab (by subst h; rfl)
      exact key _ _ _ ((degree_eq z).trans (degree_eq w).symm) fun h => hzw
        (Subtype.ext (funext fun j => by rw [Subsingleton.elim j 0]; exact h))
  inv_hom_id := by
    by_cases hn : IsZero ((X 0).obj.as.X n)
    · exact hn.eq_of_src _ _
    refine Mat_.hom_ext _ _ fun a b => ?_
    refine (Mat_.comp_apply (fromTerm X n) (intoTerm X n) a b).trans ?_
    refine ((Fintype.sum_bijective _ (placeOf_bijective X hn) _ _ fun _ => rfl).symm.trans ?_)
    refine Eq.trans ?_ (congrFun (congrFun (Category.id_comp (𝟙 ((X 0).obj.as.X n))) a) b)
    exact (Mat_.comp_apply (𝟙 ((X 0).obj.as.X n)) (𝟙 _) a b).symm

/-- The differential term by term is that of the complex. -/
theorem termDiff_eq (n : ℤ) :
    termDiff only X n = intoTerm X n ≫ (X 0).obj.as.d n (n + 1) ≫ fromTerm X (n + 1) := by
  refine Mat_.hom_ext _ _ fun z w => Eq.symm ((intoTerm_comp_fromTerm_apply _ z w).trans ?_)
  have key : ∀ (p q : ℤ) (e : p = n) (e' : q = n + 1) (a : ((X 0).obj.as.X p).ι)
      (b : ((X 0).obj.as.X q).ι),
      ((eqToHom (congrArg (X 0).obj.as.X e) : (X 0).obj.as.X p ⟶ (X 0).obj.as.X n) ≫
        (X 0).obj.as.d n (n + 1) ≫ eqToHom (congrArg (X 0).obj.as.X e'.symm)) a b =
      ((X 0).obj.as.d p q) a b := by
    rintro p q rfl rfl a b
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine (key _ _ (degree_eq z) (degree_eq w) _ _).trans (Eq.symm ?_)
  refine (Fintype.sum_unique _).trans ?_
  have h0 : (Finset.univ.filter fun j : Fin 1 => j < (default : Fin 1)) = ∅ := by decide
  rw [h0, Finset.sum_empty, Int.negOnePow_zero, Units.val_one]
  refine (one_zsmul _).trans ?_
  exact @if_pos _ _ (Subsingleton.elim (0 : Fin 1) default) _ _ (termUnit z w 0)

/-- A chain map term by term is that chain map. -/
theorem termMap_eq (f : ∀ j, (X j).obj.as ⟶ (Y j).obj.as) (n : ℤ) :
    termMap only f n = intoTerm X n ≫ (f 0).f n ≫ fromTerm Y n := by
  refine Mat_.hom_ext _ _ fun z w => Eq.symm ((intoTerm_comp_fromTerm_apply _ z w).trans ?_)
  have key : ∀ (p q : ℤ) (e : p = n) (e' : q = n) (a : ((X 0).obj.as.X p).ι)
      (b : ((Y 0).obj.as.X q).ι),
      ((eqToHom (congrArg (X 0).obj.as.X e) : (X 0).obj.as.X p ⟶ (X 0).obj.as.X n) ≫
        (f 0).f n ≫ eqToHom (congrArg (Y 0).obj.as.X e'.symm)) a b =
      ((f 0).f p ≫ eqToHom (congrArg (Y 0).obj.as.X (e.trans e'.symm))) a b := by
    rintro p q rfl rfl a b
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  refine (key _ _ (degree_eq z) (degree_eq w) _ _).trans (Eq.symm ?_)
  exact dif_pos ((degree_eq z).trans (degree_eq w).symm)

variable {E : Type*} [Category.{0} E] [Preadditive E]

/-- The matrix extension of an additive functor is additive. -/
local instance additive_mapMat {C : Type*} [Category.{0} C] [Preadditive C] (F : C ⥤ E)
    [F.Additive] : F.mapMat_.Additive where
  map_add := Mat_.hom_ext _ _ fun _ _ => F.map_add

/-- Moving the equalities of a conjugated map to a square. -/
theorem square_of_conj {D : Type*} [Category D] {P A Q B K L : D} (a : P = A) (b : Q = B)
    (d : P ⟶ Q) (u : A ⟶ K) (m : K ⟶ L) (v : B ≅ L)
    (h : eqToHom a.symm ≫ d ≫ eqToHom b = u ≫ m ≫ v.inv) :
    (eqToHom a ≫ u) ≫ m = d ≫ eqToHom b ≫ v.hom := by
  subst a b
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **In one variable, applying a functor term by term is the induced functor of homotopy
categories**, of the matrix extension of the functor. -/
theorem nonempty_iso_mapHomotopyCategory (F : ShiftedDottedTL k ⥤ E) [F.Additive]
    {Θ : (Fin 1 → ComplexColour k) ⥤ BoundedHomotopyCategory (Mat_ E)}
    (hΘ : IsTermwiseExtension (only ⋙ F) Θ) :
    Nonempty (Θ ⋙ ObjectProperty.ι _ ≅ Pi.eval (fun _ : Fin 1 => ComplexColour k) 0 ⋙
      ObjectProperty.ι _ ⋙ F.mapMat_.mapHomotopyCategory (ComplexShape.up ℤ)) := by
  obtain ⟨C, hC, e, hd, hmap⟩ := hΘ
  let G : Mat_ (ShiftedDottedTL k) ⥤ Mat_ E := F.mapMat_
  have : G.Additive := additive_mapMat F
  have hdiff : ∀ (X : Fin 1 → ComplexColour k) n,
      termDiff (only ⋙ F) X n = G.map (termDiff only X n) := fun X n => by
    refine Mat_.hom_ext _ _ fun z w => ?_
    show _ = F.map (termDiff only X n z w)
    refine Eq.trans ?_ (F.map_sum _ _).symm
    exact Finset.sum_congr rfl fun i _ => (F.map_zsmul).symm
  let φ (X : Fin 1 → ComplexColour k) :
      C X ≅ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (X 0).obj.as :=
    HomologicalComplex.Hom.isoOfComponents (fun n => eqToIso (hC X n) ≪≫ G.mapIso (termIso X n))
      fun n m hnm => by
        obtain rfl : n + 1 = m := hnm
        refine square_of_conj (hC X n) (hC X (n + 1)) _ _ _ (G.mapIso (termIso X (n + 1))) ?_
        refine (hd X n).trans ((hdiff X n).trans ?_)
        rw [termDiff_eq, G.map_comp, G.map_comp]
        rfl
  refine ⟨NatIso.ofComponents (fun X => e X ≪≫ (HomotopyCategory.quotient _ _).mapIso (φ X))
    fun {X Y} ψ => ?_⟩
  obtain ⟨g, hg, hΘg⟩ := hmap X Y fun j => (ψ j).hom.out
  have hψ : (fun j => ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map (ψ j).hom.out) :
      X ⟶ Y) = ψ := funext fun j => ObjectProperty.hom_ext _
    (HomotopyCategory.quotient_map_out (ψ j).hom)
  rw [hψ] at hΘg
  have hcomm : g ≫ (φ Y).hom =
      (φ X).hom ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (ψ 0).hom.out := by
    ext n : 1
    refine (square_of_conj (hC X n) (hC Y n) _ _ _ (G.mapIso (termIso Y n)) ?_).symm
    refine (hg n).trans ?_
    show G.map (termMap only (fun j => (ψ j).hom.out) n) = _
    rw [termMap_eq, G.map_comp, G.map_comp]
    rfl
  show (Θ.map ψ).hom ≫ (e Y).hom ≫ (HomotopyCategory.quotient _ _).map (φ Y).hom =
    ((e X).hom ≫ (HomotopyCategory.quotient _ _).map (φ X).hom) ≫
      (G.mapHomotopyCategory (ComplexShape.up ℤ)).map (ψ 0).hom
  have hG : (G.mapHomotopyCategory (ComplexShape.up ℤ)).map (ψ 0).hom =
      (HomotopyCategory.quotient _ _).map
        ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (ψ 0).hom.out) := by
    conv_lhs => rw [← HomotopyCategory.quotient_map_out (ψ 0).hom]
    rfl
  rw [hΘg, hG]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, hcomm]
  rw [Functor.map_comp]
  exact (Category.assoc _ _ _).symm

end KhovanovStudies.Termwise

end
