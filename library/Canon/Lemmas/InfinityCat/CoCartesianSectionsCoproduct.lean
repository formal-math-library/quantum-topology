import Canon.InfinityCat.CoCartesianSections
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# CoCartesian sections over a coproduct

If `K` is the coproduct of a family `K' i`, that is, if in every degree each simplex of `K` is
the image of exactly one simplex of one `K' i`, the coCartesian sections along `K` are the fibre
product over the parameter of the coCartesian sections along the `K' i`, simplex by simplex. For
prestacks this turns quasi-coherent sheaves on a coproduct into families of quasi-coherent
sheaves on the summands, as for the components of a Picard stack.

## Main results

* `InfinityCat.coCartesianSectionsRestrict_jointly_injective`: restrictions determine a simplex.
* `InfinityCat.exists_coCartesianSectionsRestrict_eq`: compatible families glue.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X B T K : SSet.{u}} {ι : Type u} {K' : ι → SSet.{u}} (a : ∀ i, K' i ⟶ K)

/-- A map out of `K ⊗ L` is glued from maps out of the `K' i ⊗ L`. -/
theorem exists_whiskerRight_comp_eq
    (ha : ∀ n, Function.Bijective fun p : Σ i, (K' i).obj n => (a p.1).app n p.2) {L : SSet.{u}}
    (F : ∀ i, K' i ⊗ L ⟶ X) : ∃ G : K ⊗ L ⟶ X, ∀ i, a i ▷ L ≫ G = F i := by
  let e := fun n => Equiv.ofBijective _ (ha n)
  let G : K ⊗ L ⟶ X :=
    { app := fun n => ↾fun z : (K ⊗ L).obj n =>
        (F ((e n).symm z.1).1).app n (((e n).symm z.1).2, z.2)
      naturality := fun n n' g => by
        ext z
        obtain ⟨z, l⟩ := z
        obtain ⟨⟨i, w⟩, rfl⟩ := (e n).surjective z
        have h : (e n').symm (K.map g (e n ⟨i, w⟩)) = ⟨i, (K' i).map g w⟩ := by
          rw [Equiv.symm_apply_eq]
          exact (NatTrans.naturality_apply (a i) g w).symm
        show (F ((e n').symm (K.map g (e n ⟨i, w⟩))).1).app n'
            (((e n').symm (K.map g (e n ⟨i, w⟩))).2, L.map g l) =
          X.map g ((F ((e n).symm (e n ⟨i, w⟩)).1).app n (((e n).symm (e n ⟨i, w⟩)).2, l))
        rw [h, Equiv.symm_apply_apply]
        exact NatTrans.naturality_apply (F i) g ((w, l) : (K' i ⊗ L).obj n) }
  refine ⟨G, fun i => ?_⟩
  ext n z
  obtain ⟨w, l⟩ := z
  show (F ((e n).symm ((a i).app n w)).1).app n (((e n).symm ((a i).app n w)).2, l) = _
  rw [show (e n).symm ((a i).app n w) = ⟨i, w⟩ from (Equiv.symm_apply_eq _).2 rfl]
  rfl

/-- Maps out of `K ⊗ L` are determined on the `K' i ⊗ L`. -/
theorem whiskerRight_comp_jointly_injective
    (ha : ∀ n, Function.Bijective fun p : Σ i, (K' i).obj n => (a p.1).app n p.2) {L : SSet.{u}}
    {G G' : K ⊗ L ⟶ X} (h : ∀ i, a i ▷ L ≫ G = a i ▷ L ≫ G') : G = G' := by
  ext n z
  obtain ⟨z, l⟩ := z
  obtain ⟨⟨i, w⟩, rfl⟩ := (ha n).2 z
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) n) ((w, l) : (K' i ⊗ L).obj n)

/-- A simplex of `Fun(K, X)` is glued from simplices on the summands. -/
theorem exists_pre_app_eq
    (ha : ∀ n, Function.Bijective fun p : Σ i, (K' i).obj n => (a p.1).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) (x : ∀ i, ((ihom (K' i)).obj X).obj Δ) :
    ∃ y : ((ihom K).obj X).obj Δ, ∀ i, ((MonoidalClosed.pre (a i)).app X).app Δ y = x i := by
  obtain ⟨n⟩ := Δ
  obtain ⟨G, hG⟩ := exists_whiskerRight_comp_eq a ha
    fun i => MonoidalClosed.uncurry (yonedaEquiv.symm (x i))
  refine ⟨yonedaEquiv (MonoidalClosed.curry G), fun i => ?_⟩
  rw [SSet.pre_app_yonedaEquiv_curry, hG, MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

/-- Simplices of `Fun(K, X)` are determined on the summands. -/
theorem pre_app_jointly_injective
    (ha : ∀ n, Function.Bijective fun p : Σ i, (K' i).obj n => (a p.1).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) {y y' : ((ihom K).obj X).obj Δ}
    (h : ∀ i, ((MonoidalClosed.pre (a i)).app X).app Δ y =
      ((MonoidalClosed.pre (a i)).app X).app Δ y') : y = y' := by
  obtain ⟨n⟩ := Δ
  obtain ⟨f, rfl⟩ := yonedaEquiv.surjective y
  obtain ⟨f', rfl⟩ := yonedaEquiv.surjective y'
  rw [← MonoidalClosed.curry_uncurry f, ← MonoidalClosed.curry_uncurry f'] at h ⊢
  congr 2
  refine whiskerRight_comp_jointly_injective a ha fun i => ?_
  have h' := h i
  rw [SSet.pre_app_yonedaEquiv_curry, SSet.pre_app_yonedaEquiv_curry] at h'
  exact MonoidalClosed.curry_injective (yonedaEquiv.injective h')

variable (q : X ⟶ B) (g : K ⊗ T ⟶ B)

/-- A simplex of coCartesian sections over a coproduct is determined by its restrictions and its
parameter. -/
theorem coCartesianSectionsRestrict_jointly_injective
    (ha : ∀ n, Function.Bijective fun p : Σ i, (K' i).obj n => (a p.1).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) {y y' : (coCartesianSections q g : SSet.{u}).obj Δ}
    (hτ : (coCartesianSectionsProj q g).app Δ y = (coCartesianSectionsProj q g).app Δ y')
    (h : ∀ i, (coCartesianSectionsRestrict q g (a i)).app Δ y =
      (coCartesianSectionsRestrict q g (a i)).app Δ y') : y = y' := by
  refine Subtype.ext (Prod.ext (pre_app_jointly_injective a ha Δ fun i => ?_) hτ)
  exact congrArg Prod.fst (congrArg Subtype.val (h i))

/-- A family of simplices of coCartesian sections on the summands with one parameter glues to a
simplex of coCartesian sections over the coproduct. -/
theorem exists_coCartesianSectionsRestrict_eq
    (ha : ∀ n, Function.Bijective fun p : Σ i, (K' i).obj n => (a p.1).app n p.2)
    (Δ : SimplexCategoryᵒᵖ) (τ : T.obj Δ)
    (x : ∀ i, (coCartesianSections q (a i ▷ T ≫ g) : SSet.{u}).obj Δ)
    (hx : ∀ i, (coCartesianSectionsProj q (a i ▷ T ≫ g)).app Δ (x i) = τ) :
    ∃ y : (coCartesianSections q g : SSet.{u}).obj Δ,
      (coCartesianSectionsProj q g).app Δ y = τ ∧
        ∀ i, (coCartesianSectionsRestrict q g (a i)).app Δ y = x i := by
  obtain ⟨y, hy⟩ := exists_pre_app_eq a ha Δ fun i => (x i).1.1
  have hq : ((ihom K).map q).app Δ y = (MonoidalClosed.curry g).app Δ τ := by
    refine pre_app_jointly_injective a ha Δ fun i => ?_
    rw [← NatTrans.comp_app_apply ((ihom K).map q), (MonoidalClosed.pre (a i)).naturality q,
      NatTrans.comp_app_apply, hy,
      ← NatTrans.comp_app_apply (MonoidalClosed.curry g), MonoidalClosed.curry_pre_app]
    have h := (x i).2.1
    rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
    exact h.trans (congrArg _ (hx i))
  refine ⟨⟨(y, τ), hq, fun v e => ?_⟩, rfl, fun i => Subtype.ext (Prod.ext (hy i) (hx i).symm)⟩
  obtain ⟨⟨i, e'⟩, rfl⟩ := (ha _).2 e
  have h := (x i).2.2 v e'
  have hyi : ((MonoidalClosed.pre (a i)).app X).app _ (((ihom K).obj X).map v.op y) =
      ((ihom (K' i)).obj X).map v.op (x i).1.1 := by
    rw [NatTrans.naturality_apply, hy]
  have h' : IsCoCartesianEdge q (((homVertexEquiv (K' i) X).symm
      (((ihom (K' i)).obj X).map v.op (x i).1.1)).app _ e') := h
  rw [← hyi, homVertexEquiv_symm_pre_app] at h'
  exact h'

end InfinityCat
