/-
The operators of Hodge theory under maps of truncated semi-simplicial varieties.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.ComplexLevels
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Filtration
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Forms

/-!
# Functoriality of the operators of Hodge theory

A map of double complexes that commutes with `∂` and the rotations commutes with the operators of
the types on the cohomology.  So the pull-back of forms along a map of truncated semi-simplicial
varieties does, and it respects the Hodge filtrations.

## Main definitions

* `FurtherNotions.WeightFiltration.formMap f`: the pull-back of complex forms along `f`.

## Main results

* `FurtherNotions.WeightFiltration.formMap_typeMap`
* `FurtherNotions.WeightFiltration.HodgeOperators.map_mem_hodgeFiltration`
-/

noncomputable section

namespace FurtherNotions.WeightFiltration

universe u v v' w w'

namespace HodgeOperators

variable {K : DoubleComplex.{0, v} ℂ} {L : DoubleComplex.{0, w} ℂ} {O : HodgeOperators K}
  {O' : HodgeOperators L} {φ : DoubleComplex.Hom K L} {n : ℕ}

/-- **The operator of the types is natural.** -/
theorem map_typeMap (hdel : ∀ p q x, O'.del.c p q (φ.f p q x) = φ.f p (q + 1) (O.del.c p q x))
    (hrot : ∀ p q x, O'.rot p q (φ.f p q x) = φ.f p q (O.rot p q x)) (x : K.Cohomology n) :
    φ.map n (O.typeMap n x) = O'.typeMap n (φ.map n x) := by
  let g : DoubleComplex.Hom O.del.ker O'.del.ker :=
    { f p q := (φ.f p q).restrict fun x hx => by
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hdel, hx, map_zero]
      f_d p q x := Subtype.ext (φ.f_d p q x.1)
      f_δ p q x := Subtype.ext (φ.f_δ p q x.1) }
  obtain ⟨x, rfl⟩ := (O.cohomologyEquiv n).surjective x
  induction x using Submodule.Quotient.induction_on with | _ x
  refine (congrArg (φ.map n) (O.typeMap_apply _)).trans
    (Eq.trans ?_ (O'.typeMap_apply (g.map n (Submodule.Quotient.mk x))).symm)
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => funext fun q => ?_))
  exact (map_smul _ _ _).trans (congrArg _ (hrot p q _).symm)

/-- A map that commutes with the operators of the types respects the Hodge filtrations. -/
theorem map_mem_hodgeFiltration {g : K.Cohomology n →ₗ[ℂ] L.Cohomology n}
    (hg : ∀ x, g (O.typeMap n x) = O'.typeMap n (g x)) {a : ℤ} {x : K.Cohomology n}
    (hx : x ∈ O.hodgeFiltration n a) : g x ∈ O'.hodgeFiltration n a := by
  rw [← iSup_eigenspace_typeMap] at hx ⊢
  refine (iSup₂_le fun b hb x hx => ?_ :
    _ ≤ (⨆ b ∈ Set.Ici a, (O'.typeMap n).eigenspace ((rotationNumber ^ 2) ^ b)).comap g) hx
  refine Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ?_)
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [← hg, hx, map_smul]

/-- A map that commutes with the operators of the types is strict for the Hodge filtrations. -/
theorem exists_mem_hodgeFiltration {g : K.Cohomology n →ₗ[ℂ] L.Cohomology n}
    (hg : ∀ x, g (O.typeMap n x) = O'.typeMap n (g x)) {a : ℤ} {x : K.Cohomology n}
    (hx : g x ∈ O'.hodgeFiltration n a) : ∃ y ∈ O.hodgeFiltration n a, g y = g x := by
  rw [← iSup_eigenspace_typeMap] at hx ⊢
  refine exists_mem_biSup_eigenspace hg injective_rotationNumber_zpow
    (s := (Finset.range (n + 1)).map Nat.castEmbedding) ?_ ?_ _ hx
  · simpa [Finset.prod_map] using O.aeval_typeMap n
  · simpa [Finset.prod_map] using O'.aeval_typeMap n

end HodgeOperators

open Module Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {a b a' b' : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {g : Z' → Z} {m r : ℕ} {h : r ≤ m}
  {Y : SmoothTruncation Z' r} {X : SmoothTruncation Z m} (f : TruncationHomOver g h Y X) {n : ℕ}

/-- The complexification of the cohomology of the levels is natural. -/
theorem CochainFunctor.complexClass_map {F : CochainFunctor.{0, v} ℝ}
    (c : Complexification ((F.levels X).doubleComplex.Cohomology n)) :
    complexClass F Y n (Complexification.map ((F.levelsMap f).doubleHom.map n) c) =
      (F.complexify.levelsMap f).doubleHom.map n (complexClass F X n c) := by
  obtain ⟨u, v⟩ := c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [complexClass_mk]
  refine (complexClass_mk _ _).trans (congrArg Submodule.Quotient.mk (Subtype.ext ?_))
  refine funext fun p => funext fun q => funext fun i => (Complexification.ofReal_add _ _).trans ?_
  exact (congrArg (Complexification.map (F.map (f.isRegular p i.down) q))
    (Complexification.ofReal_add _ _)).symm

/-- The pull-back of complex forms along a map of truncated semi-simplicial varieties. -/
abbrev formMap : DoubleComplex.Hom (complexForms X) (complexForms Y) :=
  (componentForms.product.complexify.levelsMap f).doubleHom

/-- The pull-back of forms commutes with the operator of the types. -/
theorem formMap_typeMap (x : (complexForms X).Cohomology n) :
    (formMap f).map n ((formOperators X).typeMap n x) =
      (formOperators Y).typeMap n ((formMap f).map n x) :=
  HodgeOperators.map_typeMap
    (fun p _ _ => funext fun i => del_map
      (fun q x => (componentForms.product.map_d (f.isRegular p i.down) q x).symm)
      (varietyConjDeriv_map (f.isRegular p i.down)) _)
    (fun p _ _ => funext fun i => Prod.ext (varietyRotation_map (f.isRegular p i.down) _)
      (varietyRotation_map (f.isRegular p i.down) _)) x

end FurtherNotions.WeightFiltration
