import Canon.InfinityCat.DeltaMonoidal
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.BaseChange
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Products with a Kan complex as coCartesian fibrations

For a Kan complex `K` and a simplicial set `S`, the projection of `S ⊗ K` onto `S` is a
coCartesian fibration all of whose edges are coCartesian; its fibres are copies of `K`, and the
identity of `K` is a functor associated to every edge of `S`.  Over the base `N((Δⁿ)ᵒᵖ)` this
gives an infinity-category with `n` compatible tensor products, and over the nerve of the
pointed finite sets a symmetric monoidal infinity-category, as soon as the diagonal maps of
`K` to its powers are equivalences: the one-object infinity-category with its tensor products,
with `K` in place of the point.

## Main definitions and results

* `InfinityCat.innerFibration_fst`, `InfinityCat.isCoCartesianEdge_fst`,
  `InfinityCat.isCoCartesianFibration_fst`: the projection is a coCartesian fibration, and
  every edge is coCartesian.
* `InfinityCat.fibreFstIso`: the fibres of the projection are copies of `K`.
* `InfinityCat.isAssociatedFunctor_fst`: the identity of `K` is associated to every edge.
* `InfinityCat.isEquivalence_pi_lift_fibreFst`: the product of such functors is an equivalence
  when the diagonal map of `K` is one.
* `InfinityCat.isDeltaMonoidal_fst`: the projection of `N((Δⁿ)ᵒᵖ) ⊗ K` is a `Δⁿ`-monoidal
  infinity-category.
* `InfinityCat.isSymmetricMonoidal_fst`: the projection of `N(Fin_*) ⊗ K` is a symmetric
  monoidal infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable (S K : SSet.{u})

/-- The projection of a product with a quasicategory onto the other factor is an inner
fibration. -/
theorem innerFibration_fst [Quasicategory K] : InnerFibration (fst S K) := by
  refine ⟨fun A B i hi => ?_⟩
  obtain @⟨m, j, h0, hm⟩ := hi
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (f ≫ snd S K) h0 hm
  refine ⟨⟨{ l := lift g σ, fac_left := ?_, fac_right := lift_fst _ _ }⟩⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, sq.w]
  · rw [Category.assoc, lift_snd, hσ]

/-- Every edge of a product with a Kan complex is coCartesian for the projection onto the
other factor. -/
theorem isCoCartesianEdge_fst [KanComplex K] (e : (S ⊗ K : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (fst S K) e := by
  intro n σ₀ τ h _
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (σ₀ ≫ snd S K)
  refine ⟨lift τ σ, ?_, lift_fst _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, h]
  · rw [Category.assoc, lift_snd, hσ]

/-- The projection of a product with a Kan complex onto the other factor is a coCartesian
fibration. -/
theorem isCoCartesianFibration_fst [KanComplex K] : IsCoCartesianFibration (fst S K) := by
  refine ⟨innerFibration_fst S K, fun x f hf => ?_⟩
  refine ⟨(f, K.σ 0 x.2), ?_, rfl, isCoCartesianEdge_fst S K _⟩
  exact Prod.ext hf (δ_comp_σ_succ_apply (i := 0) x.2)

/-- The fibre of the projection of a product onto its first factor is the second factor. -/
def fibreFstIso (s : S _⦋0⦌) : (fibre (fst S K) s : SSet.{u}) ≅ K where
  hom := (fibre (fst S K) s).ι ≫ snd S K
  inv := Subcomplex.lift (lift (const s) (𝟙 K)) (range_le_fibre _ s _ (lift_fst _ _))
  hom_inv_id := by
    rw [← cancel_mono (fibre (fst S K) s).ι, Category.assoc, Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, Category.id_comp, fibre_ι_comp, comp_const,
        comp_const]
    · rw [Category.assoc, Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := by rw [← Category.assoc, Subcomplex.lift_ι, lift_snd]

variable {S}

/-- The functor between the fibres of the projection of a product with a Kan complex `K` onto
the other factor that is the identity of `K` is associated to every edge of the base. -/
theorem isAssociatedFunctor_fst [KanComplex K] {s t : S _⦋0⦌} (f : Edge s t) :
    IsAssociatedFunctor (fst S K) f ((fibreFstIso S K s).hom ≫ (fibreFstIso S K t).inv) := by
  refine ⟨lift (snd _ _ ≫ yonedaEquiv.symm f.edge) (fst _ _ ≫ (fibre (fst S K) s).ι ≫ snd S K),
    ⟨lift_fst _ _, fun k => isCoCartesianEdge_fst S K _⟩, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ι₀_snd_yonedaEquiv_symm, f.src_eq, fibre_ι_comp]
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ι₁_snd_yonedaEquiv_symm, f.tgt_eq, Category.assoc,
        fibre_ι_comp, comp_const]
    · rw [Category.assoc, lift_snd, ι₁_fst_assoc, Category.assoc, Category.assoc]
      exact ((Category.comp_id _).symm.trans
        (congrArg ((fibreFstIso S K s).hom ≫ ·) (fibreFstIso S K t).inv_hom_id.symm))

/-- The product, over an index type, of copies of the functor between two fibres of the
projection of a product with `K` that is the identity of `K` is an equivalence as soon as the
diagonal map of `K` to its power is one. -/
theorem isEquivalence_pi_lift_fibreFst {ι : Type} (s t : S _⦋0⦌)
    (hK : IsEquivalence (Pi.lift fun _ : ι => 𝟙 K)) :
    IsEquivalence (Pi.lift fun _ : ι => (fibreFstIso S K s).hom ≫ (fibreFstIso S K t).inv) := by
  have h : (Pi.lift fun _ : ι => (fibreFstIso S K s).hom ≫ (fibreFstIso S K t).inv) =
      (fibreFstIso S K s).hom ≫ (Pi.lift fun _ : ι => 𝟙 K) ≫
        (Pi.mapIso fun _ : ι => (fibreFstIso S K t).symm).hom :=
    Pi.hom_ext _ _ fun c => by simp
  rw [h]
  exact hK.iso_comp_iso _ _

variable {n : ℕ}

/-- The product of the base `N((Δⁿ)ᵒᵖ)` with a Kan complex `K` whose diagonal maps to its
powers indexed by the cells of the objects of `Δⁿ` are equivalences, with its projection to the
base, is a `Δⁿ`-monoidal infinity-category. -/
theorem isDeltaMonoidal_fst [KanComplex K]
    (hK : ∀ I : Fin n → SimplexCategory, IsEquivalence (Pi.lift fun _ : DeltaN.Cell I => 𝟙 K)) :
    IsDeltaMonoidal n (fst (NDelta.{u} n) K) where
  isCoCartesianFibration := isCoCartesianFibration_fst _ K
  segal I := ⟨fun _ => (fibreFstIso _ K _).hom ≫ (fibreFstIso _ K _).inv,
    fun _ => isAssociatedFunctor_fst K _, isEquivalence_pi_lift_fibreFst K _ _ (hK I)⟩

/-- The product of the nerve of the pointed finite sets with a Kan complex `K` whose diagonal
maps to its finite powers are equivalences, with its projection to the nerve of the pointed
finite sets, is a symmetric monoidal infinity-category. -/
theorem isSymmetricMonoidal_fst [KanComplex K]
    (hK : ∀ n : ℕ, IsEquivalence (Pi.lift fun _ : Fin n => 𝟙 K)) :
    IsSymmetricMonoidal (fst NFin.{u} K) where
  isCoCartesianFibration := isCoCartesianFibration_fst _ K
  segal n := ⟨fun _ => (fibreFstIso _ K _).hom ≫ (fibreFstIso _ K _).inv,
    fun _ => isAssociatedFunctor_fst K _, isEquivalence_pi_lift_fibreFst K _ _ (hK n)⟩

end InfinityCat
