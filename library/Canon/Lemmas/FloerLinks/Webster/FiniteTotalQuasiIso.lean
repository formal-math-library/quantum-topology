/-
Quasi-isomorphisms of totalisations of finite complexes of functors.
-/
import Canon.Lemmas.Algebra.Homology.BoundedTotal
import Canon.Lemmas.Algebra.Homology.RowBicomplex
import Canon.Lemmas.FloerLinks.Webster.TotalAdjunction
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Quasi-isomorphisms of totalisations of finite complexes of functors

In an abelian category with an exact functor to modules that reflects isomorphisms, such as the
finite-dimensional graded modules, a map of bicomplexes supported in finitely many second degrees
gives a quasi-isomorphism of total complexes when it is one on every row, and also when it is one
on every column and the first degrees are bounded above. So the totalisation of a finite complex
of exact functors preserves quasi-isomorphisms, and a natural transformation that is a
quasi-isomorphism on the terms of a complex bounded above is one on the totalisations.

## Main definitions

* `FloerLinks.Webster.TotalReflectsQuasiIso`: the totalisation of a functor detects
  quasi-isomorphisms.

## Main results

* `FloerLinks.Webster.quasiIso_total_map_of_rows`
* `FloerLinks.Webster.quasiIso_total_map_of_columns`
* `FloerLinks.Webster.quasiIso_finTot_map`
-/

open CategoryTheory Limits ComplexShape HomologicalComplex₂

noncomputable section

namespace FloerLinks.Webster

universe w v u v' u' r

variable {B : Type u} [Category.{v} B] [Abelian B] {R : Type r} [Ring R]
  (G : B ⥤ ModuleCat.{w} R) [G.Additive] [G.PreservesHomology] [G.ReflectsIsomorphisms]
  (s : Finset ℤ) {K L : HomologicalComplex₂ B (up ℤ) (up ℤ)} [K.HasTotal (up ℤ)]
  [L.HasTotal (up ℤ)] (φ : K ⟶ L)

omit [K.HasTotal (up ℤ)] in
/-- A bicomplex supported in finitely many second degrees has finitely many summands in each
total degree. -/
theorem finite_of_secondSupport (hK : ∀ p q, q ∉ s → IsZero ((K.X p).X q))
    (n : ℤ) : ∃ t : Finset ℤ, ∀ p ∉ t, IsZero ((K.X p).X (n - p)) :=
  ⟨s.image (n - ·), fun p hp => hK p _ fun h =>
    hp (Finset.mem_image.2 ⟨n - p, h, sub_sub_cancel n p⟩)⟩

omit [K.HasTotal (up ℤ)] [G.PreservesHomology] [G.ReflectsIsomorphisms] in
/-- The entries of the bicomplex keep their finite support. -/
theorem mapEntries_secondSupport (hK : ∀ p q, q ∉ s → IsZero ((K.X p).X q)) (p q : ℤ)
    (hq : q ∉ s) : IsZero (((mapEntries G K).X p).X q) :=
  G.map_isZero (hK p q hq)

/-- Exact functors that reflect isomorphisms detect quasi-isomorphisms of total complexes. -/
theorem quasiIso_total_map_iff (hK : ∀ p q, q ∉ s → IsZero ((K.X p).X q))
    (hL : ∀ p q, q ∉ s → IsZero ((L.X p).X q)) [(mapEntries G K).HasTotal (up ℤ)]
    [(mapEntries G L).HasTotal (up ℤ)] :
    QuasiIso (total.map φ (up ℤ)) ↔
      QuasiIso (total.map (((G.mapHomologicalComplex (up ℤ)).mapHomologicalComplex (up ℤ)).map φ)
        (up ℤ)) := by
  have := isIso_totalMapComparison_of_finite K G (finite_of_secondSupport s hK)
  have := isIso_totalMapComparison_of_finite L G (finite_of_secondSupport s hL)
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology (total.map φ (up ℤ)) G]
  refine (quasiIso_iff_of_arrow_mk_iso _ _ ?_).symm
  exact Arrow.isoMk (asIso (totalMapComparison G K)) (asIso (totalMapComparison G L))
    (totalMapComparison_naturality G K φ).symm

include G in
/-- **Columns**: a map that is a quasi-isomorphism on every column is one on total complexes, for
first degrees bounded above and second degrees in a finite set. -/
theorem quasiIso_total_map_of_columns (b : ℤ) (hKb : ∀ p, b < p → IsZero (K.X p))
    (hLb : ∀ p, b < p → IsZero (L.X p)) (hK : ∀ p q, q ∉ s → IsZero ((K.X p).X q))
    (hL : ∀ p q, q ∉ s → IsZero ((L.X p).X q)) (hφ : ∀ p, QuasiIso (φ.f p)) :
    QuasiIso (total.map φ (up ℤ)) := by
  have := hasTotal_of_finite _ (finite_of_secondSupport s (mapEntries_secondSupport G s hK))
  have := hasTotal_of_finite _ (finite_of_secondSupport s (mapEntries_secondSupport G s hL))
  rw [quasiIso_total_map_iff G s φ hK hL]
  exact quasiIso_totalMap_of_bounded _ b
    (fun p hp => (G.mapHomologicalComplex (up ℤ)).map_isZero (hKb p hp))
    (fun p hp => (G.mapHomologicalComplex (up ℤ)).map_isZero (hLb p hp))
    fun p => HomologicalComplex.quasiIso_map_of_preservesHomology (φ.f p) G

include G in
/-- **Rows**: a map that is a quasi-isomorphism on every row is one on total complexes, for
second degrees in a finite set. -/
theorem quasiIso_total_map_of_rows (hK : ∀ p q, q ∉ s → IsZero ((K.X p).X q))
    (hL : ∀ p q, q ∉ s → IsZero ((L.X p).X q))
    (hφ : ∀ q, QuasiIso (((flipFunctor B (up ℤ) (up ℤ)).map φ).f q)) :
    QuasiIso (total.map φ (up ℤ)) := by
  have := hasTotal_of_finite _ (finite_of_secondSupport s (mapEntries_secondSupport G s hK))
  have := hasTotal_of_finite _ (finite_of_secondSupport s (mapEntries_secondSupport G s hL))
  rw [quasiIso_total_map_iff G s φ hK hL]
  set ψ := ((G.mapHomologicalComplex (up ℤ)).mapHomologicalComplex (up ℤ)).map φ
  obtain ⟨b, hb⟩ : ∃ b, ∀ q ∈ s, q ≤ b := ⟨∑ q ∈ s, |q|, fun q hq =>
    (le_abs_self q).trans (Finset.single_le_sum (f := fun q => |q|) (fun i _ => abs_nonneg i) hq)⟩
  have hflip : QuasiIso (total.map (flipMap ψ) (up ℤ)) := by
    refine quasiIso_totalMap_of_bounded _ b (fun q hq => ?_) (fun q hq => ?_) fun q => ?_
    · exact (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun p =>
        (mapEntries_secondSupport G s hK p q fun h => absurd (hb q h) (by omega)).eq_of_src _ _)
    · exact (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun p =>
        (mapEntries_secondSupport G s hL p q fun h => absurd (hb q h) (by omega)).eq_of_src _ _)
    · exact HomologicalComplex.quasiIso_map_of_preservesHomology
        (((flipFunctor B (up ℤ) (up ℤ)).map φ).f q) G
  rw [show total.map ψ (up ℤ) = ((mapEntries G K).totalFlipIso (up ℤ)).inv ≫
      total.map (flipMap ψ) (up ℤ) ≫ ((mapEntries G L).totalFlipIso (up ℤ)).hom by
    rw [totalFlipIso_hom_naturality, Iso.inv_hom_id_assoc]]
  infer_instance

variable {A : Type u'} [Category.{v'} A] [Abelian A] {Φ Φ' : A ⥤ CochainComplex B ℤ} [Φ.Additive]
  [Φ'.Additive] [HasTotals Φ] [HasTotals Φ']

variable (Φ) in
/-- A map is a quasi-isomorphism if the totalisation of `Φ` sends it to one. -/
def TotalReflectsQuasiIso : Prop :=
  ∀ ⦃X Y : CochainComplex A ℤ⦄ (f : X ⟶ Y), QuasiIso ((finTot Φ).map f) → QuasiIso f

include G in
/-- The totalisation of a finite complex of exact functors preserves quasi-isomorphisms. -/
theorem quasiIso_finTot_map (hΦ : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Φ.obj M).X q))
    [∀ q, (Φ ⋙ HomologicalComplex.eval B (up ℤ) q).PreservesHomology]
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [QuasiIso f] : QuasiIso ((finTot Φ).map f) :=
  quasiIso_total_map_of_rows G s _ (fun p => hΦ (X.X p)) (fun p => hΦ (Y.X p)) fun q =>
    HomologicalComplex.quasiIso_map_of_preservesHomology f
      (Φ ⋙ HomologicalComplex.eval B (up ℤ) q)

include G in
/-- A natural transformation that is a quasi-isomorphism on the terms of a complex bounded above
is one on the totalisations. -/
theorem quasiIso_finTot_app (hΦ : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Φ.obj M).X q))
    (hΦ' : ∀ (M : A) (q : ℤ), q ∉ s → IsZero ((Φ'.obj M).X q)) (η : Φ ⟶ Φ')
    (X : CochainComplex A ℤ) (b : ℤ) (hX : ∀ i, b < i → IsZero (X.X i))
    (hη : ∀ i, QuasiIso (η.app (X.X i))) :
    QuasiIso (total.map ((NatTrans.mapHomologicalComplex η (up ℤ)).app X) (up ℤ)) :=
  quasiIso_total_map_of_columns G s _ b (fun i hi => Φ.map_isZero (hX i hi))
    (fun i hi => Φ'.map_isZero (hX i hi)) (fun i => hΦ (X.X i)) (fun i => hΦ' (X.X i)) hη

end FloerLinks.Webster
