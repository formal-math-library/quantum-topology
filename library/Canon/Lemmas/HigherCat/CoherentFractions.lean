import Canon.Lemmas.HigherCat.CoherentReindex
import Canon.Lemmas.HigherCat.ResolutionEvaluation
import Canon.Lemmas.Supplements.HigherCat.CoherentEquivalence
import Canon.Published3.SimplicialSet.InjectivelyFibrant

/-!
# Fractions of homotopy coherent transformations

A homotopy coherent transformation whose components are weak homotopy equivalences can be divided
out: every coherent transformation `t` with the same source is, up to a path, the given one followed
by a natural transformation, when the target is injectively fibrant. The targets may be restrictions
along a functor that loses nothing between them.

## Main results

* `HigherCat.coherentNat.exists_π₀_mk_ofNatTrans`: every coherent transformation to an injectively
  fibrant diagram lies in the path component of a natural one.
* `HigherCat.coherentNat.exists_natTrans_postcomp`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

variable {D D' : Type} [SmallCategory D] [SmallCategory D']

/-- The restriction of evaluation along the unit of the cobar resolution is the identity. -/
theorem cobar.precomp_unit_evaluation (G : D ⥤ SSet.{u}) :
    (coherentNat.precomp (cobar.unit G) G).app _ (cobar.evaluation G) =
      coherentNat.ofNatTrans (𝟙 G) := by
  have h := cobar.precomp_transpose_evaluation (coherentNat.ofNatTrans (𝟙 G))
  rwa [cobar.transpose_ofNatTrans, Category.id_comp] at h

namespace coherentNat

/-- Coherent transformations out of the cobar resolution whose restrictions along the unit lie in
one path component lie in one path component. -/
theorem π₀_mk_eq_of_precomp_unit {G H : D ⥤ SSet.{u}} (hH : ∀ d, SSet.KanComplex (H.obj d))
    {φ ψ : coherentNat (cobar G) H _⦋0⦌}
    (h : SSet.π₀.mk ((precomp (cobar.unit G) H).app (op ⦋0⦌) φ) =
      SSet.π₀.mk ((precomp (cobar.unit G) H).app (op ⦋0⦌) ψ)) :
    SSet.π₀.mk φ = SSet.π₀.mk ψ :=
  (HigherFusion.coherentNat.isWeakEquivalence_precomp _ (cobar.isWeakEquivalence_unit_app G)
    hH).bijective_mapπ₀.1 h

/-- Every homotopy coherent transformation to an injectively fibrant diagram of Kan complexes lies
in the path component of a natural transformation. -/
theorem exists_π₀_mk_ofNatTrans {F G : D ⥤ SSet.{u}} (hG : Published3.IsInjectivelyFibrant G)
    (kG : ∀ d, SSet.KanComplex (G.obj d)) (φ : coherentNat F G _⦋0⦌) :
    ∃ a : F ⟶ G, SSet.π₀.mk (ofNatTrans a) = SSet.π₀.mk φ := by
  have : Mono (cobar.unit G) :=
    have (d : D) : Mono ((cobar.unit G).app d) := mono_of_mono_fac (cobar.unit_eval G d)
    NatTrans.mono_of_mono_app _
  obtain ⟨r, hr⟩ := hG (cobar.unit G) (cobar.isWeakEquivalence_unit_app G) (𝟙 G)
  have h : SSet.π₀.mk (ofNatTrans r) = SSet.π₀.mk (cobar.evaluation G) :=
    π₀_mk_eq_of_precomp_unit kG (by rw [precomp_ofNatTrans, hr, cobar.precomp_unit_evaluation])
  refine ⟨cobar.transpose φ ≫ r, ?_⟩
  rw [← precomp_ofNatTrans, ← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk, cobar.precomp_transpose_evaluation]

/-- **Fractions of coherent transformations.** Let restriction along `Φ` lose nothing between the
diagrams `H` and `T`, and let `T` be injectively fibrant. Then every homotopy coherent
transformation `t` from `F` to the restriction of `T` is, up to a path, a given one `c` from `F` to
the restriction of `H` with weak homotopy equivalences as components, followed by a natural
transformation from `H` to `T`. -/
theorem exists_natTrans_postcomp (Φ : D ⥤ D') {F : D ⥤ SSet.{0}} {H T : D' ⥤ SSet.{0}}
    (hT : ∀ d, SSet.KanComplex (T.obj d)) (hI : Published3.IsInjectivelyFibrant T)
    (hΦ : IsWeakEquivalence (reindex Φ H T)) (c : coherentNat F (Φ ⋙ H) _⦋0⦌)
    (hc : ∀ d, IsWeakEquivalence (component c d)) (t : coherentNat F (Φ ⋙ T) _⦋0⦌) :
    ∃ a : H ⟶ T, SSet.π₀.mk ((postcomp F (Functor.whiskerLeft Φ a)).app (op ⦋0⦌) c) =
      SSet.π₀.mk t := by
  have kT (d : D) : SSet.KanComplex ((Φ ⋙ T).obj d) := hT _
  have hc' (d : D) : IsWeakEquivalence ((cobar.transpose c).app d) :=
    (cobar.isWeakEquivalence_eval _ d).of_comp_right
      ((Supplements.transpose_eval c d).symm ▸ hc d)
  obtain ⟨v, hv⟩ := (HigherFusion.coherentNat.isWeakEquivalence_precomp _ hc' kT).bijective_mapπ₀.2
    (SSet.π₀.mk t)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨w, hw⟩ := hΦ.bijective_mapπ₀.2
    (SSet.π₀.mk ((precomp (cobar.unit (Φ ⋙ H)) (Φ ⋙ T)).app (op ⦋0⦌) v))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  obtain ⟨a, ha⟩ := exists_π₀_mk_ofNatTrans hI hT w
  refine ⟨a, ?_⟩
  have h : SSet.π₀.mk ((postcomp _ (Functor.whiskerLeft Φ a)).app (op ⦋0⦌)
      (cobar.evaluation (Φ ⋙ H))) = SSet.π₀.mk v := π₀_mk_eq_of_precomp_unit kT (by
    rw [← hw, ← ha, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, precomp_postcomp,
      NatTrans.comp_app_apply, cobar.precomp_unit_evaluation, postcomp_ofNatTrans,
      Category.id_comp]
    rfl)
  rw [← hv, ← h, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, precomp_postcomp,
    NatTrans.comp_app_apply, cobar.precomp_transpose_evaluation]

end coherentNat

end HigherCat
