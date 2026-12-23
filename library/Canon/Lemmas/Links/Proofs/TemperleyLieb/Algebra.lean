import Canon.Lemmas.SharedLemmasB.Proofs.TemperleyLiebCategory
import Canon.Lemmas.TemperleyLieb.Presentation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra
import Canon.Skein.TemperleyLieb.Basic

/-!
# The Temperley–Lieb algebra by relations and by planar matchings

`TemperleyLieb R δ n` is the algebra with generators `e₁, …, eₙ₋₁` and the Temperley–Lieb
relations. `Canon.TemperleyLieb δ n` consists of the combinations of planar matchings of `n` bottom
and `n` top points, multiplied by stacking. The two algebras are isomorphic, and each generator
corresponds to the matching with a cap and a cup at its two strands.

## Main results

* `Published.Links.TemperleyLieb.algEquiv`: the isomorphism of the two algebras.
* `Published.Links.TemperleyLieb.algEquiv_e`: its values on the generators.
-/

noncomputable section

open CategoryTheory

namespace Published.Links.TemperleyLieb

universe u

variable (R : Type u) [CommRing R] (δ : R) (n : ℕ)

/-- The homomorphism from the presented algebra to planar matchings that sends each generator to
the matching with a cap and a cup at its two strands. -/
def toMatchings : _root_.TemperleyLieb R δ n →ₐ[R] Canon.TemperleyLieb δ n :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (Canon.TL.e δ), by
    rintro x y (⟨i, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · simpa only [map_mul, map_smul, FreeAlgebra.lift_ι_apply] using Canon.TL.e_mul_self i
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using
        Canon.TL.e_mul_e_mul_e (h.imp Eq.symm Eq.symm)
    · simpa only [map_mul, FreeAlgebra.lift_ι_apply] using Canon.TL.e_comm (.inl h)⟩

variable {R δ n}

/-- The homomorphism on a generator. -/
theorem toMatchings_e (i : Fin (n - 1)) :
    toMatchings R δ n (_root_.TemperleyLieb.e R δ n i) = Canon.TL.e δ i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

variable (R δ n) in
/-- The algebra of diagrams `TemperleyLiebB.TL`, with its diagrams read as planar matchings. -/
def diagramEquiv : TemperleyLiebB.TL R δ n ≃ₐ[R] Canon.TemperleyLieb δ n :=
  AlgEquiv.ofLinearEquiv (SharedLemmasB.toMatchings R δ n n)
    ((SharedLemmasB.tlFunctor R δ).map_id (TemperleyLiebB.TLCat.obj R δ n))
    fun x y => SharedLemmasB.toMatchings_compose (δ := δ) y x

/-- The diagram of a generator is the matching with a cap and a cup at its two strands. -/
theorem toMatching_cupCap (i : Fin (n - 1)) (hi : (i : ℕ) + 1 < n) :
    TemperleyLiebB.Diagram.toMatching (TemperleyLiebB.Diagram.cupCap (n := n) i hi) =
      Canon.PlanarMatching.capCup i := by
  refine Canon.PlanarMatching.ext (funext fun x => ?_)
  change TemperleyLiebB.cupCapPartner i hi x = Canon.PlanarMatching.capCupPartner i x
  rcases x with j | j <;>
    simp only [TemperleyLiebB.cupCapPartner, Canon.PlanarMatching.capCupPartner, Sum.elim_inl,
      Sum.elim_inr, Fin.ext_iff, Equiv.swap_apply_def] <;>
    split_ifs <;> simp_all

/-- The generators of the algebra of diagrams are those of the algebra of planar matchings. -/
theorem diagramEquiv_gen (i : Fin (n - 1)) (hi : (i : ℕ) + 1 < n) :
    diagramEquiv R δ n (TemperleyLiebB.TL.gen R δ i hi) = Canon.TL.e δ i := by
  refine (congrArg (diagramEquiv R δ n)
    (congrFun Finsupp.coe_basisSingleOne (TemperleyLiebB.Diagram.cupCap (n := n) i hi))).trans ?_
  refine (SharedLemmasB.toMatchings_single (δ := δ) _ 1).trans ?_
  rw [toMatching_cupCap]
  rfl

/-- The planar matchings of the generators go back to the generators of the presented algebra. -/
theorem exists_leftInverse : ∃ f : Canon.TemperleyLieb δ n →ₐ[R] _root_.TemperleyLieb R δ n,
    ∀ i, f (Canon.TL.e δ i) = _root_.TemperleyLieb.e R δ n i := by
  have rel {x y} (h : _root_.TemperleyLieb.Rel R δ n x y) := RingQuot.mkAlgHom_rel R h
  let a : ℕ → _root_.TemperleyLieb R δ n := fun i =>
    if h : i < n - 1 then _root_.TemperleyLieb.e R δ n ⟨i, h⟩ else 0
  have ha {i : ℕ} (h : i + 1 < n) : a i = _root_.TemperleyLieb.e R δ n ⟨i, by omega⟩ :=
    dif_pos (by omega)
  obtain ⟨f, hf⟩ := TemperleyLiebB.TL.exists_algHom_of_relations (n := n) (δ := δ) a
    (fun i hi => by
      rw [ha hi]
      simpa only [map_mul, map_smul, _root_.TemperleyLieb.e] using
        rel (.inl ⟨⟨i, by omega⟩, rfl, rfl⟩))
    (fun i j hi hj hij => by
      rw [ha hi, ha hj]
      simpa only [map_mul, _root_.TemperleyLieb.e] using
        rel (.inr (.inl ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij.symm.imp Eq.symm Eq.symm, rfl, rfl⟩)))
    (fun i j hi hj hij => by
      rw [ha hi, ha hj]
      simpa only [map_mul, _root_.TemperleyLieb.e] using
        rel (.inr (.inr ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, rfl, rfl⟩)))
  refine ⟨f.comp (diagramEquiv R δ n).symm.toAlgHom, fun i => ?_⟩
  have hi : (i : ℕ) + 1 < n := by omega
  rw [← diagramEquiv_gen i hi]
  exact (congrArg f ((diagramEquiv R δ n).symm_apply_apply _)).trans ((hf _ hi).trans (ha hi))

/-- The homomorphism to planar matchings is bijective. -/
theorem toMatchings_bijective : Function.Bijective (toMatchings R δ n) := by
  obtain ⟨f, hf⟩ := exists_leftInverse (δ := δ) (n := n)
  constructor
  · have h : f.comp (toMatchings R δ n) = AlgHom.id R _ :=
      RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun i =>
        (congrArg f (toMatchings_e i)).trans (hf i)))
    exact Function.LeftInverse.injective (AlgHom.congr_fun h)
  · rw [← AlgHom.range_eq_top, eq_top_iff, ← Canon.TL.adjoin_range_e, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, toMatchings_e i⟩

variable (R δ n) in
/-- **The two Temperley–Lieb algebras are isomorphic**: `TemperleyLieb R δ n`, given by generators
and relations, and `Canon.TemperleyLieb δ n`, the combinations of planar matchings multiplied by
stacking. -/
def algEquiv : _root_.TemperleyLieb R δ n ≃ₐ[R] Canon.TemperleyLieb δ n :=
  AlgEquiv.ofBijective (toMatchings R δ n) toMatchings_bijective

/-- The isomorphism sends each generator of `TemperleyLieb R δ n` to the generator of
`Canon.TemperleyLieb δ n` at the same two strands. -/
theorem algEquiv_e (i : Fin (n - 1)) :
    algEquiv R δ n (_root_.TemperleyLieb.e R δ n i) = Canon.TL.e δ i :=
  toMatchings_e i

end Published.Links.TemperleyLieb
