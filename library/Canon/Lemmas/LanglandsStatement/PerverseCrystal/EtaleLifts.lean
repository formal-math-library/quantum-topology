import Canon.Lemmas.LanglandsSpectral.SL.EtaleDeRhamSquare

/-!
# Étale algebras and lifts over reductions

Let `a` be a reduced algebra, `σ : a ⟶ b` a map to a reduced algebra and `B` an étale algebra over
the reduction of `a` that maps isomorphically to that of `b`.  Then `σ` is étale, and `b` is initial
among the algebras under `a` with a map from `B` to their reductions.

## Main results

* `DerivedGeometry.reductionUnder`: the reductions of the algebras under `a`;
* `DerivedGeometry.etale_of_reduction`: `σ` is étale;
* `DerivedGeometry.isInitial_elementsFibre_of_etale`: the initial lift.
-/

universe u

open CategoryTheory Limits Opposite

noncomputable section

namespace DerivedGeometry

open LanglandsSpectral (elementsFibre existsUnique_etaleLift_of_ker_le_nilradical)

variable {k : Type u} [CommRing k]

/-- The reductions of the algebras under `a`, with the maps from that of `a`. -/
def reductionUnder (a : CommAlgCat.{u} k) :
    Under a ⥤ (coyoneda.obj (op ((CommAlgCat.nilradicalReduction k).obj a))).Elements where
  obj X := ⟨(CommAlgCat.nilradicalReduction k).obj X.right,
    (CommAlgCat.nilradicalReduction k).map X.hom⟩
  map m := CategoryOfElements.homMk _ _ ((CommAlgCat.nilradicalReduction k).map m.right)
    (((CommAlgCat.nilradicalReduction k).map_comp _ _).symm.trans
      (congrArg _ (Under.w m)))
  map_id _ := CategoryOfElements.ext _ _ _ ((CommAlgCat.nilradicalReduction k).map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ ((CommAlgCat.nilradicalReduction k).map_comp _ _)

/-- A reduced algebra is its reduced quotient. -/
theorem isIso_toReduction (c : CommAlgCat.{u} k) [IsReduced c] :
    IsIso ((CommAlgCat.toReduction k).app c) := by
  have h : Function.Bijective (Ideal.Quotient.mkₐ k (nilradical c)) :=
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => (mem_nilradical.1
      (Ideal.Quotient.eq_zero_iff_mem.1 hx)).eq_zero, Ideal.Quotient.mk_surjective⟩
  exact (CommAlgCat.isoMk (X := c) (Y := (CommAlgCat.nilradicalReduction k).obj c)
    (AlgEquiv.ofBijective _ h)).isIso_hom

/-- An étale map followed by an isomorphism is étale. -/
theorem etale_comp_iso {a b c : CommAlgCat.{u} k} {f : a ⟶ b} (hf : f.hom.toRingHom.Etale)
    (g : b ⟶ c) [IsIso g] : (f ≫ g).hom.toRingHom.Etale :=
  RingHom.Etale.respectsIso.1 f.hom.toRingHom (CommAlgCat.algEquivOfIso (asIso g)).toRingEquiv hf

/-- An isomorphism followed by an étale map is étale. -/
theorem etale_iso_comp {a b c : CommAlgCat.{u} k} (f : a ⟶ b) [IsIso f] {g : b ⟶ c}
    (hg : g.hom.toRingHom.Etale) : (f ≫ g).hom.toRingHom.Etale :=
  RingHom.Etale.respectsIso.2 g.hom.toRingHom (CommAlgCat.algEquivOfIso (asIso f)).toRingEquiv hg

variable {a b B : CommAlgCat.{u} k} {σ : a ⟶ b} {ψ : (CommAlgCat.nilradicalReduction k).obj a ⟶ B}
  {y : B ⟶ (CommAlgCat.nilradicalReduction k).obj b}

/-- **A map between reduced algebras with étale reduction is étale.** -/
theorem etale_of_reduction [IsReduced a] [IsReduced b]
    (hψ : ψ.hom.toRingHom.Etale) [IsIso y]
    (h : ψ ≫ y = (CommAlgCat.nilradicalReduction k).map σ) : σ.hom.toRingHom.Etale := by
  have := isIso_toReduction a
  have := isIso_toReduction b
  have e : σ = (CommAlgCat.toReduction k).app a ≫ (ψ ≫ y) ≫
      inv ((CommAlgCat.toReduction k).app b) := by
    rw [h, ← Category.assoc, IsIso.eq_comp_inv]
    exact (CommAlgCat.toReduction k).naturality σ
  rw [e]
  exact etale_iso_comp _ (etale_comp_iso (etale_comp_iso hψ y) _)

/-- **An étale algebra has an initial lift over reductions.** -/
theorem isInitial_elementsFibre_of_etale [IsReduced a] [IsReduced b]
    (hψ : ψ.hom.toRingHom.Etale) [IsIso y]
    (h : ψ ≫ y = (CommAlgCat.nilradicalReduction k).map σ) :
    Nonempty (IsInitial (Functor.elementsMk (elementsFibre (coyoneda.map ψ.op) (reductionUnder a))
      (Under.mk σ) ⟨y, h⟩)) := by
  have hσ := etale_of_reduction hψ h
  have := isIso_toReduction b
  let r := (CommAlgCat.toReduction k).app b
  have hnat : ∀ {c d : CommAlgCat.{u} k} (g : c ⟶ d),
      g ≫ (CommAlgCat.toReduction k).app d =
        (CommAlgCat.toReduction k).app c ≫ (CommAlgCat.nilradicalReduction k).map g :=
    fun g => (CommAlgCat.toReduction k).naturality g
  have key : ∀ q : (elementsFibre (coyoneda.map ψ.op) (reductionUnder a)).Elements,
      Nonempty (Unique ((Functor.elementsMk (elementsFibre (coyoneda.map ψ.op) (reductionUnder a))
        (Under.mk σ) ⟨y, h⟩) ⟶ q)) := by
    rintro ⟨Y, w, hw⟩
    change B ⟶ (CommAlgCat.nilradicalReduction k).obj Y.right at w
    change ψ ≫ w = (CommAlgCat.nilradicalReduction k).map Y.hom at hw
    let f : b ⟶ (CommAlgCat.nilradicalReduction k).obj Y.right := r ≫ inv y ≫ w
    have hf : σ ≫ f = Y.hom ≫ (CommAlgCat.toReduction k).app Y.right := by
      rw [hnat, ← hw]
      change σ ≫ (CommAlgCat.toReduction k).app b ≫ inv y ≫ w = _
      rw [reassoc_of% hnat σ, ← h, Category.assoc, IsIso.hom_inv_id_assoc]
    have hiff : ∀ g : b ⟶ Y.right, g ≫ (CommAlgCat.toReduction k).app Y.right = f ↔
        y ≫ (CommAlgCat.nilradicalReduction k).map g = w := fun g => by
      rw [hnat]
      change r ≫ _ = r ≫ _ ↔ _
      rw [cancel_epi, IsIso.eq_inv_comp]
    let := σ.hom.toRingHom.toAlgebra
    let := Y.hom.hom.toRingHom.toAlgebra
    have : Algebra.Etale a b := hσ
    let l : b →ₐ[a] Y.right ⧸ nilradical Y.right :=
      { f.hom.toRingHom with commutes' := fun r => ConcreteCategory.congr_hom hf r }
    obtain ⟨g, hg, hu⟩ := existsUnique_etaleLift_of_ker_le_nilradical
      (Ideal.Quotient.mkₐ a (nilradical Y.right)) Ideal.Quotient.mk_surjective
      (fun y hy => Ideal.Quotient.eq_zero_iff_mem.1 hy) l
    have hk : ∀ c : k, g (algebraMap k b c) = algebraMap k Y.right c := fun c => by
      rw [← σ.hom.commutes c, ← Y.hom.hom.commutes c]
      exact g.commutes (algebraMap k a c)
    let g₁ : b ⟶ Y.right := CommAlgCat.ofHom { g.toRingHom with commutes' := hk }
    have hg₁ : σ ≫ g₁ = Y.hom := CommAlgCat.hom_ext (AlgHom.ext fun r => g.commutes r)
    exact ⟨{
      default := CategoryOfElements.homMk _ _ (Under.homMk g₁ hg₁) (Subtype.ext
        ((hiff g₁).1 (CommAlgCat.hom_ext (AlgHom.ext fun e => DFunLike.congr_fun hg e))))
      uniq := fun n => CategoryOfElements.ext _ _ _ (Under.UnderMorphism.ext (by
        have hn := (hiff n.1.right).2 (congrArg Subtype.val n.2)
        have hn' : σ ≫ n.1.right = Y.hom := Under.w n.1
        let g' : b →ₐ[a] Y.right :=
          { n.1.right.hom.toRingHom with
            commutes' := fun r => ConcreteCategory.congr_hom hn' r }
        have := hu g' (AlgHom.ext fun e => ConcreteCategory.congr_hom hn e)
        exact CommAlgCat.hom_ext (AlgHom.ext fun e => DFunLike.congr_fun this e))) }⟩
  exact ⟨@IsInitial.ofUnique _ _ _ fun q => (key q).some⟩

end DerivedGeometry
