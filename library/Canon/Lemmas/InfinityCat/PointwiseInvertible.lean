import Canon.InfinityCat.Equivalence
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# Pointwise invertible natural transformations are invertible

An edge of `Fun(K, C)`, for a quasicategory `C`, is invertible as soon as each of its component
edges is.  Let `i : Δ[1] ⟶ L` invert the edge of the interval, with the lifting property of
`InfinityCat.LocalizationExistence.LiftsInverting`.  Read as a map from `K` to the arrows of `C`,
the edge has values among the invertible arrows, so it lifts to a map from `K` to `Fun(L, C)`,
which says that it factors through `i`.

## Main results

* `InfinityCat.isInvertibleEdge_of_components`: the criterion for an edge of `Fun(K, C)`.
* `InfinityCat.IsInvertibleTransformation.isInvertibleEdge_curry`: an invertible transformation
  is an invertible edge of `Fun(K, C)`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet MorphismProperty

namespace InfinityCat

variable {K C : SSet.{u}} [Quasicategory C]

open LocalizationExistence in
/-- A map `h : K ⊗ Δ[1] ⟶ C` whose component edges are invertible gives an invertible edge of
`Fun(K, C)`. -/
theorem isInvertibleEdge_curry_of_components (h : K ⊗ Δ[1] ⟶ C)
    (hh : ∀ k : K _⦋0⦌, C.IsInvertibleEdge (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    ((ihom K).obj C).IsInvertibleEdge (yonedaEquiv (curry h)) := by
  let w : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 _)
  obtain ⟨L, i, hL, hi, hlift⟩ := exists_liftsInverting (fun e : (Δ[1] : SSet.{u}) _⦋1⦌ => e = w)
  let V : ((ihom Δ[1]).obj C).Subcomplex :=
    InfinityCat.fullSubcomplex _ {G | C.IsInvertibleEdge ((homOfVertex G).app _ w)}
  let P : (ihom L).obj C ⟶ (ihom Δ[1]).obj C := (pre i).app C
  let r : ((V.preimage P : ((ihom L).obj C).Subcomplex) : SSet.{u}) ⟶ (V : SSet.{u}) :=
    V.fromPreimage P
  have hr : (monomorphisms SSet.{u}).rlp r := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {u v} sq => ?_⟩
    have w₁ : (u ≫ (V.preimage P).ι) ≫ P = ∂Δ[n].ι ≫ v ≫ V.ι := by
      rw [Category.assoc]
      exact congrArg (· ≫ V.ι) sq.w
    obtain ⟨W, hW₁, hW₂⟩ := hlift C n _ _ w₁ fun k e he => by
      rw [he]
      exact (vertex_mem_fullSubcomplex_iff _).1 (v.app _ k).2
    have hWV : Subcomplex.range W ≤ V.preimage P := by
      rintro Δ _ ⟨z, rfl⟩
      change P.app _ _ ∈ V.obj Δ
      rw [← NatTrans.comp_app_apply, hW₂]
      exact (v.app Δ z).2
    exact ⟨⟨
      { l := Subcomplex.lift W hWV
        fac_left := (cancel_mono (V.preimage P).ι).1 hW₁
        fac_right := (cancel_mono V.ι).1 hW₂ }⟩⟩
  let G : K ⟶ (ihom Δ[1]).obj C := curry ((β_ _ _).hom ≫ h)
  have hG : Subcomplex.range G ≤ V := range_le_fullSubcomplex G fun k => by
    change C.IsInvertibleEdge ((homOfVertex (G.app _ k)).app _ w)
    have e : homOfVertex (G.app _ k) = lift (SSet.const k) (𝟙 Δ[1]) ≫ h := by
      rw [homOfVertex, yonedaEquiv_symm_zero, ← const_comp, uncurry_natural_left, uncurry_curry]
      simp only [lift_whiskerLeft_assoc, comp_const]
      rw [← Category.assoc]
      congr 1
    rw [e]
    exact hh k
  have := hr ((⊥ : K.Subcomplex).ι) (inferInstanceAs (Mono _))
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : K.Subcomplex).ι r
      (Subcomplex.lift G hG) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let H : K ⟶ (ihom L).obj C := sq.lift ≫ (V.preimage P).ι
  have hH : H ≫ P = G := by
    change (sq.lift ≫ (V.preimage P).ι) ≫ P = G
    rw [Category.assoc, show (V.preimage P).ι ≫ P = r ≫ V.ι from rfl, sq.fac_right_assoc,
      Subcomplex.lift_ι]
  let g : L ⟶ (ihom K).obj C := curry ((β_ _ _).hom ≫ uncurry H)
  have hg : i ≫ g = curry h := by
    rw [← curry_natural_left]
    congr 1
    rw [BraidedCategory.braiding_naturality_right_assoc]
    have h' := congrArg uncurry hH
    rw [uncurry_pre_app, uncurry_curry] at h'
    rw [h', SymmetricCategory.symmetry_assoc]
  have he : yonedaEquiv (curry h) = g.app _ (i.app _ w) := by
    rw [← hg, SSet.yonedaEquiv_comp]
    rfl
  rw [he]
  exact isInvertibleEdge_app g (hi w rfl)

/-- An edge of `Fun(K, C)` all of whose values at vertices of `K` are invertible is invertible. -/
theorem isInvertibleEdge_of_components {x y : ((ihom K).obj C) _⦋0⦌} (e : Edge x y)
    (he : ∀ k : K _⦋0⦌, C.IsInvertibleEdge ((evalAt C k).app _ e.edge)) :
    ((ihom K).obj C).IsInvertibleEdge e.edge := by
  have h := isInvertibleEdge_curry_of_components (uncurry (yonedaEquiv.symm e.edge)) fun k => by
    refine cast (congrArg C.IsInvertibleEdge ?_) (he k)
    rw [uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
    apply yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_comp, evalAt]
    simp [← Category.assoc]
  rwa [curry_uncurry, Equiv.apply_symm_apply] at h

/-- An invertible natural transformation is an invertible edge of the quasicategory of
functors. -/
theorem IsInvertibleTransformation.isInvertibleEdge_curry {h : K ⊗ Δ[1] ⟶ C}
    (hh : IsInvertibleTransformation h) :
    ((ihom K).obj C).IsInvertibleEdge (yonedaEquiv (curry h)) :=
  isInvertibleEdge_curry_of_components h fun k => by
    obtain ⟨I⟩ := (hh k).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩

end InfinityCat
