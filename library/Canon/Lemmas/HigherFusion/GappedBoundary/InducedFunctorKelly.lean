/-
Bimodule functors induced on relative Deligne–Kelly products of bimodule categories: existence
and uniqueness.
-/
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.Lemmas.TensorCat.LineatorDetection
import Canon.Lemmas.TensorCat.RightExactLinear
import Canon.TensorCat.RelativeDeligneKelly

/-!
# Induced functors on relative Deligne–Kelly products

The arguments for relative Deligne products into abelian categories (`DeligneGenerators`,
`InducedFunctor`, `InducedFunctorExistence` in `Canon.Lemmas.TensorCat`), for relative
Deligne–Kelly products and targets with finite colimits.

* `HigherFusion.exists_iso_of_kelly`: functors out of such a product are isomorphic when their
  values on the universal functor are, compatibly with the balancing.
* `HigherFusion.exists_isInducedFunctor`: two bimodule functors induce one on the products.
* `HigherFusion.nonempty_iso_of_isInducedFunctor`: the induced functor is unique up to
  isomorphism.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open PrTensorLemmas (IsBalancedComparison pureLeftLineator pureRightLineator
  pureLeftLineator_hom pureRightLineator_hom pureLeftLineator_naturality_left
  pureLeftLineator_naturality_right pureLeftLineator_balancing
  pureRightLineator_naturality_left pureRightLineator_naturality_right
  pureRightLineator_balancing restrictBalanced restrictBalanced_isBimoduleBalanced
  isInducedFunctorIso_of_isBalancedComparison)

universe w v u

variable {k : Type w} [Field k]

section Generators

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]
variable {b : BalancedFunctor k B M N P}

/-- Two transformations of right exact linear functors out of a relative Deligne–Kelly product
that agree on the values of the universal functor are equal. -/
theorem detectsNatTrans_of_kelly (hb : IsRelativeDeligneKellyProduct k b) {K K' : P ⥤ L}
    (hK : IsRightExactLinear k K) (hK' : IsRightExactLinear k K') : b.DetectsNatTrans K K' := by
  intro θ θ' h
  have := hb.isEquivalence L
  let X : (rightExactLinear k P L).FullSubcategory := ⟨K, hK⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨K', hK'⟩
  let a : X ⟶ X' := ObjectProperty.homMk θ
  let a' : X ⟶ X' := ObjectProperty.homMk θ'
  have e : (b.postcompFunctor L).map a = (b.postcompFunctor L).map a' :=
    BalancedFunctor.Hom.ext (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => h m n)))
  exact congrArg (fun t => t.hom) ((b.postcompFunctor L).map_injective e)

/-- Two right exact linear functors out of a relative Deligne–Kelly product are isomorphic when
their values on the universal functor are, naturally and compatibly with the balancing, by an
isomorphism with the given components. -/
theorem exists_iso_of_kelly (hb : IsRelativeDeligneKellyProduct k b) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((b.functor.obj m).obj n) ≅ H'.obj ((b.functor.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ (θ m' n').hom =
        (θ m n).hom ≫ H'.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g))
    (hbal : ∀ (m : M) (c : B) (n : N),
      H.map (b.balancing m c n).hom ≫ (θ m (c ⊙ₗ n)).hom =
        (θ (m ⊙ᵣ c) n).hom ≫ H'.map (b.balancing m c n).hom) :
    ∃ φ : H ≅ H', ∀ (m : M) (n : N), φ.hom.app ((b.functor.obj m).obj n) = (θ m n).hom := by
  have hE := hb.isEquivalence L
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((b.functor.obj m).map g) ≫ (θ m n').hom =
        (θ m n).hom ≫ H'.map ((b.functor.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((b.functor.map f).app n) ≫ (θ m' n).hom =
        (θ m n).hom ≫ H'.map ((b.functor.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let iso : (b.postcompFunctor L).obj X ≅ (b.postcompFunctor L).obj X' :=
    BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => θ m n) (fun {n n'} g => hθ₁ m g))
        (fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n)))
      (fun m c n => hbal m c n)
  refine ⟨(ObjectProperty.ι _).mapIso ((b.postcompFunctor L).preimageIso iso), fun m n => ?_⟩
  have h1 : (b.postcompFunctor L).map ((b.postcompFunctor L).preimageIso iso).hom = iso.hom :=
    (b.postcompFunctor L).map_preimage iso.hom
  exact congrArg (fun t : (b.postcompFunctor L).obj X ⟶ (b.postcompFunctor L).obj X' =>
    (t.natTrans.app m).app n) h1

end Generators

variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']

section comparison

variable {b : BalancedFunctor k B M N P}

variable [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {R : BalancedFunctor k B M N P'}
  [∀ n : N, Functor.LeftLinear (R.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (R.functor.obj m) C]
  {H₀ : P ⥤ P'}

variable (e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n)

/-- On a relative Deligne–Kelly product `b : M × N → P` of bimodule categories, the left
lineators that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` with a balanced functor `R`
of bimodule categories prescribes at the objects `b (m, n)` extend to a natural family of
isomorphisms `H₀ (a ⊙ₗ q) ≅ a ⊙ₗ H₀ q` on all of `P`. -/
theorem exists_leftLineator_of_kelly (hU : IsRelativeDeligneKellyProduct k b)
    [HasFiniteColimits P']
    (hb : b.IsBimoduleBalanced A C) (hR : R.IsBimoduleBalanced A C)
    (hH : IsRightExactLinear k H₀)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (he : IsBalancedComparison b R H₀ e) (a : A) :
    ∃ t : ∀ q : P, H₀.obj (a ⊙ₗ q) ≅ a ⊙ₗ H₀.obj q,
      (∀ {q q' : P} (f : q ⟶ q'), H₀.map (a ⊴ₗ f) ≫ (t q').hom = (t q).hom ≫ (a ⊴ₗ H₀.map f)) ∧
        ∀ (m : M) (n : N), (t ((b.functor.obj m).obj n)).hom = (pureLeftLineator e a m n).hom := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_kelly hU ((hPl a).comp hH) (hH.comp (hP'l a))
    (fun m n => pureLeftLineator e a m n)
    (fun {m m' n n'} f g => by
      change H₀.map (a ⊴ₗ ((b.functor.map f).app n ≫ (b.functor.obj m').map g)) ≫
          (pureLeftLineator e a m' n').hom =
        (pureLeftLineator e a m n).hom ≫
          (a ⊴ₗ H₀.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g))
      rw [MonoidalLeftAction.actionHomRight_comp, H₀.map_comp, Category.assoc,
        pureLeftLineator_naturality_right hb hR he a m' g,
        reassoc_of% (pureLeftLineator_naturality_left he a f n), H₀.map_comp,
        MonoidalLeftAction.actionHomRight_comp])
    (fun m β n => pureLeftLineator_balancing hb hR he a m β n)
  exact ⟨fun q => φ.app q, fun f => φ.hom.naturality f, hφ⟩

/-- On a relative Deligne–Kelly product `b : M × N → P` of bimodule categories, the right
lineators that a comparison `e m n : H₀ (b (m, n)) ≅ R (m, n)` with a balanced functor `R`
of bimodule categories prescribes at the objects `b (m, n)` extend to a natural family of
isomorphisms `H₀ (q ⊙ᵣ c) ≅ H₀ q ⊙ᵣ c` on all of `P`. -/
theorem exists_rightLineator_of_kelly (hU : IsRelativeDeligneKellyProduct k b)
    [HasFiniteColimits P']
    (hb : b.IsBimoduleBalanced A C) (hR : R.IsBimoduleBalanced A C)
    (hH : IsRightExactLinear k H₀)
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (he : IsBalancedComparison b R H₀ e) (c : C) :
    ∃ t : ∀ q : P, H₀.obj (q ⊙ᵣ c) ≅ H₀.obj q ⊙ᵣ c,
      (∀ {q q' : P} (f : q ⟶ q'), H₀.map (f ⊵ᵣ c) ≫ (t q').hom = (t q).hom ≫ (H₀.map f ⊵ᵣ c)) ∧
        ∀ (m : M) (n : N),
          (t ((b.functor.obj m).obj n)).hom = (pureRightLineator e m n c).hom := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_kelly hU ((hPr c).comp hH) (hH.comp (hP'r c))
    (fun m n => pureRightLineator e m n c)
    (fun {m m' n n'} f g => by
      change H₀.map (((b.functor.map f).app n ≫ (b.functor.obj m').map g) ⊵ᵣ c) ≫
          (pureRightLineator e m' n' c).hom =
        (pureRightLineator e m n c).hom ≫
          (H₀.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ⊵ᵣ c)
      rw [MonoidalRightAction.comp_actionHomLeft, H₀.map_comp, Category.assoc,
        pureRightLineator_naturality_right he m' g c,
        reassoc_of% (pureRightLineator_naturality_left hb hR he f n c), H₀.map_comp,
        MonoidalRightAction.comp_actionHomLeft])
    (fun m β n => pureRightLineator_balancing hb hR he m β n c)
  exact ⟨fun q => φ.app q, fun f => φ.hom.naturality f, hφ⟩

/-- The universal property of a relative Deligne–Kelly product `b : M × N → P` of bimodule
categories, for balanced functors of bimodule categories: when `P'` has finite colimits, such a
functor `R : M × N → P'` factors through `b` by a bimodule functor `H : P → P'`, by isomorphisms
`e m n : H (b (m, n)) ≅ R (m, n)` compatible with the balancings and with all lineators. -/
theorem exists_bimoduleFunctor_isBalancedComparison_of_kelly
    (hU : IsRelativeDeligneKellyProduct k b)
    [HasFiniteColimits P']
    (hb : b.IsBimoduleBalanced A C) (hR : R.IsBimoduleBalanced A C)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c)) :
    ∃ (H : BimoduleFunctor k A C P P')
      (e : ∀ (m : M) (n : N),
        H.toFunctor.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n),
      IsBalancedComparison b R H.toFunctor e ∧
        (∀ (a : A) (m : M) (n : N),
          H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
              δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫ (a ⊴ₗ (e m n).hom) =
            (e (a ⊙ₗ m) n).hom ≫ δₗ (R.functor.flip.obj n) a m) ∧
        ∀ (m : M) (n : N) (c : C),
          H.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
              δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫ ((e m n).hom ⊵ᵣ c) =
            (e m (n ⊙ᵣ c)).hom ≫ δᵣ (R.functor.obj m) n c := by
  obtain ⟨H₀, hH, ⟨φ⟩⟩ : ∃ (H₀ : P ⥤ P') (hH : IsRightExactLinear k H₀),
      Nonempty (b.postcomp H₀ hH ≅ R) := by
    have := hU.isEquivalence P'
    exact ⟨_, ((b.postcompFunctor P').objPreimage R).property,
      ⟨(b.postcompFunctor P').objObjPreimageIso R⟩⟩
  let e : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n :=
    fun m n => ((BalancedFunctor.functorIso φ).app m).app n
  have he : IsBalancedComparison b R H₀ e :=
    ⟨fun f n => congrArg (fun t => t.app n)
        ((BalancedFunctor.functorIso φ).hom.naturality f),
      fun m _ _ g => ((BalancedFunctor.functorIso φ).hom.app m).naturality g,
      fun m β n => φ.hom.comm m β n⟩
  choose tl htl hpl using fun a => exists_leftLineator_of_kelly e hU hb hR hH hPl hP'l he a
  choose tr htr hpr using fun c => exists_rightLineator_of_kelly e hU hb hR hH hPr hP'r he c
  let H : BimoduleFunctor k A C P P' :=
    { toFunctor := H₀
      leftLinear := leftLinearOfLineator H₀ tl
        (fun {a a'} f q => leftLineator_naturality_obj he f
          (detectsNatTrans_of_kelly hU ((hPl a).comp hH) (hH.comp (hP'l a')))
          (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a') q)
        (fun a _ _ g => htl a g)
        (fun a a' q => leftLineator_associativity he a a'
          (detectsNatTrans_of_kelly hU ((hPl (a ⊗ a')).comp hH)
            (hH.comp ((hP'l a').comp (hP'l a))))
          (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tl a' q).hom) (htl a') (hpl a')
          (fun q => (tl (a ⊗ a') q).hom) (htl (a ⊗ a')) (hpl (a ⊗ a')) q)
        (fun q => leftLineator_unitality he
          (detectsNatTrans_of_kelly hU ((hPl (𝟙_ A)).comp hH) hH) (fun q => (tl (𝟙_ A) q).hom)
          (htl (𝟙_ A)) (hpl (𝟙_ A)) q)
      rightLinear := rightLinearOfLineator H₀ (fun q c => tr c q)
        (fun q {c c'} f => rightLineator_naturality_obj he f
          (detectsNatTrans_of_kelly hU ((hPr c).comp hH) (hH.comp (hP'r c')))
          (fun q => (tr c q).hom) (htr c) (hpr c) (fun q => (tr c' q).hom) (htr c') (hpr c') q)
        (fun g c => htr c g)
        (fun q c c' => rightLineator_associativity he c c'
          (detectsNatTrans_of_kelly hU ((hPr (c ⊗ c')).comp hH)
            (hH.comp ((hP'r c).comp (hP'r c'))))
          (fun q => (tr c q).hom) (htr c) (hpr c) (fun q => (tr c' q).hom) (htr c') (hpr c')
          (fun q => (tr (c ⊗ c') q).hom) (htr (c ⊗ c')) (hpr (c ⊗ c')) q)
        (fun q => rightLineator_unitality he
          (detectsNatTrans_of_kelly hU ((hPr (𝟙_ C)).comp hH) hH) (fun q => (tr (𝟙_ C) q).hom)
          (htr (𝟙_ C)) (hpr (𝟙_ C)) q)
      isRightExactLinear := hH
      middle := fun a q c => lineators_middle hb hR a c
        (detectsNatTrans_of_kelly hU ((hPl a).comp ((hPr c).comp hH))
          (hH.comp ((hP'r c).comp (hP'l a))))
        (fun q => (tl a q).hom) (htl a) (hpl a) (fun q => (tr c q).hom) (htr c) (hpr c) q }
  refine ⟨H, e, he, fun a m n => ?_, fun m n c => ?_⟩
  · have h1 : H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ H₀.map (μₗ (b.functor.flip.obj n) a m) =
        𝟙 _ := by
      rw [← H₀.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, H₀.map_id]
    have h2 : (a ⊴ₗ (e m n).inv) ≫ (a ⊴ₗ (e m n).hom) = 𝟙 _ := by
      rw [← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
        MonoidalLeftAction.actionHomRight_id]
    change H₀.map (δₗ (b.functor.flip.obj n) a m) ≫ (tl a ((b.functor.obj m).obj n)).hom ≫
      (a ⊴ₗ (e m n).hom) = (e (a ⊙ₗ m) n).hom ≫ δₗ (R.functor.flip.obj n) a m
    rw [hpl a m n, pureLeftLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)
  · have h1 : H₀.map (δᵣ (b.functor.obj m) n c) ≫ H₀.map (μᵣ (b.functor.obj m) n c) =
        𝟙 _ := by
      rw [← H₀.map_comp, Functor.RightLinear.δᵣ_comp_μᵣ, H₀.map_id]
    have h2 : ((e m n).inv ⊵ᵣ c) ≫ ((e m n).hom ⊵ᵣ c) = 𝟙 _ := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
        MonoidalRightAction.id_actionHomLeft]
    change H₀.map (δᵣ (b.functor.obj m) n c) ≫ (tr c ((b.functor.obj m).obj n)).hom ≫
      ((e m n).hom ⊵ᵣ c) = (e m (n ⊙ᵣ c)).hom ≫ δᵣ (R.functor.obj m) n c
    rw [hpr c m n, pureRightLineator_hom]
    simp only [Category.assoc]
    rw [reassoc_of% h1, h2]
    exact (Category.assoc _ _ _).symm.trans (Category.comp_id _)

end comparison

section induced

variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]

/-- Existence of induced functors: for a relative Deligne–Kelly product `b : M × N → P` and a
balanced functor `b' : M' × N' → P'` of bimodule categories, with `P'` finitely cocomplete, a
pair of bimodule functors `F : M → M'` and `G : N → N'` induces a bimodule functor `P → P'`. -/
theorem exists_isInducedFunctor (hU : IsRelativeDeligneKellyProduct k b)
    [HasFiniteColimits P']
    (hb : b.IsBimoduleBalanced A C) (hb' : b'.IsBimoduleBalanced A C)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (F : BimoduleFunctor k A B M M') (G : BimoduleFunctor k B C N N') :
    ∃ H : BimoduleFunctor k A C P P', IsInducedFunctor b b' F G H := by
  obtain ⟨H, e, he, hl, hr⟩ := exists_bimoduleFunctor_isBalancedComparison_of_kelly hU
    (R := restrictBalanced b' F G) hb (restrictBalanced_isBimoduleBalanced b' F G hb')
    hPl hPr hP'l hP'r
  exact ⟨H, e, isInducedFunctorIso_of_isBalancedComparison he hl hr⟩

end induced

section unique

variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {F : BimoduleFunctor k A B M M'} {G : BimoduleFunctor k B C N N'}
  {H H' : BimoduleFunctor k A C P P'}

/-- The induced functor is unique up to isomorphism of bimodule functors: when `b` is a relative
Deligne–Kelly product, the outer actions on `P` and `P'` are right exact linear in the module
variable and `P'` has finite colimits, two bimodule functors induced by the same pair are
isomorphic. -/
theorem nonempty_iso_of_isInducedFunctor [HasFiniteColimits P']
    (hb : IsRelativeDeligneKellyProduct k b)
    (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (h : IsInducedFunctor b b' F G H) (h' : IsInducedFunctor b b' F G H') :
    Nonempty (H ≅ H') := by
  obtain ⟨e, hnat, hbal, hl, hr⟩ := h
  obtain ⟨e', hnat', hbal', hl', hr'⟩ := h'
  let θ := fun m n => e m n ≪≫ (e' m n).symm
  have hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ (θ m' n').hom =
        (θ m n).hom ≫
          H'.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) :=
    fun {m m' n n'} f g => by
      change H.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫
          (e m' n').hom ≫ (e' m' n').inv =
        ((e m n).hom ≫ (e' m n).inv) ≫
          H'.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g)
      rw [← Category.assoc, hnat f g, Category.assoc, Category.assoc, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
      exact (hnat' f g).symm
  obtain ⟨φ, hφ⟩ := exists_iso_of_kelly hb H.isRightExactLinear H'.isRightExactLinear θ
    (fun f g => hθ f g)
    (fun m β n => by
        change H.toFunctor.map (b.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom ≫
            (e' m (β ⊙ₗ n)).inv =
          ((e (m ⊙ᵣ β) n).hom ≫ (e' (m ⊙ᵣ β) n).inv) ≫
            H'.toFunctor.map (b.balancing m β n).hom
        rw [← cancel_mono ((e' m (β ⊙ₗ n)).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n))]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [hbal m β n, hbal' m β n, Iso.inv_hom_id_assoc])
  have hφe : ∀ (m : M) (n : N),
      φ.hom.app ((b.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := hφ
  -- the isomorphism is compatible with the left lineators
  have hleft : ∀ (a : A) (p : P),
      δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.hom.app p) = φ.hom.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p := by
    intro a p
    let τ₁ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
      { app := fun p => δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.hom.app p)
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ δₗ H.toFunctor a p' ≫ (a ⊴ₗ φ.hom.app p') =
            (δₗ H.toFunctor a p ≫ (a ⊴ₗ φ.hom.app p)) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            φ.hom.naturality] }
    let τ₂ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
      { app := fun p => φ.hom.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ φ.hom.app (a ⊙ₗ p') ≫ δₗ H'.toFunctor a p' =
            (φ.hom.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, φ.hom.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have key : τ₁ = τ₂ := by
      refine detectsNatTrans_of_kelly hb ((hPl a).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (hP'l a)) _ _ (fun m n => ?_)
      change δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ φ.hom.app ((b.functor.obj m).obj n)) =
        φ.hom.app (a ⊙ₗ (b.functor.obj m).obj n) ≫
          δₗ H'.toFunctor a ((b.functor.obj m).obj n)
      have h1 := φ.hom.naturality (δₗ (b.functor.flip.obj n) a m)
      change H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
          φ.hom.app (a ⊙ₗ (b.functor.obj m).obj n) =
        φ.hom.app ((b.functor.obj (a ⊙ₗ m)).obj n) ≫
          H'.toFunctor.map (δₗ (b.functor.flip.obj n) a m) at h1
      have h2 := hl a m n
      have h3 := hl' a m n
      rw [← cancel_epi (H.toFunctor.map (δₗ (b.functor.flip.obj n) a m)), reassoc_of% h1,
        hφe, hφe, MonoidalLeftAction.actionHomRight_comp, reassoc_of% h2, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalLeftAction.actionHomRight_comp,
        Iso.hom_inv_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id]
    exact congrArg (fun t => t.app p) key
  -- and with the right lineators
  have hright : ∀ (p : P) (c : C),
      δᵣ H.toFunctor p c ≫ (φ.hom.app p ⊵ᵣ c) = φ.hom.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c := by
    intro p c
    let τ₁ : (MonoidalRightAction.curriedAction C P).obj c ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj c :=
      { app := fun p => δᵣ H.toFunctor p c ≫ (φ.hom.app p ⊵ᵣ c)
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ c) ≫ δᵣ H.toFunctor p' c ≫ (φ.hom.app p' ⊵ᵣ c) =
            (δᵣ H.toFunctor p c ≫ (φ.hom.app p ⊵ᵣ c)) ≫ (H'.toFunctor.map f ⊵ᵣ c)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            φ.hom.naturality] }
    let τ₂ : (MonoidalRightAction.curriedAction C P).obj c ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj c :=
      { app := fun p => φ.hom.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ c) ≫ φ.hom.app (p' ⊙ᵣ c) ≫ δᵣ H'.toFunctor p' c =
            (φ.hom.app (p ⊙ᵣ c) ≫ δᵣ H'.toFunctor p c) ≫ (H'.toFunctor.map f ⊵ᵣ c)
          rw [← Category.assoc, φ.hom.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have key : τ₁ = τ₂ := by
      refine detectsNatTrans_of_kelly hb ((hPr c).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (hP'r c)) _ _ (fun m n => ?_)
      change δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫
          (φ.hom.app ((b.functor.obj m).obj n) ⊵ᵣ c) =
        φ.hom.app ((b.functor.obj m).obj n ⊙ᵣ c) ≫
          δᵣ H'.toFunctor ((b.functor.obj m).obj n) c
      have h1 := φ.hom.naturality (δᵣ (b.functor.obj m) n c)
      have h2 := hr m n c
      have h3 := hr' m n c
      rw [← cancel_epi (H.toFunctor.map (δᵣ (b.functor.obj m) n c)), reassoc_of% h1, hφe,
        hφe, MonoidalRightAction.comp_actionHomLeft, reassoc_of% h2, Category.assoc]
      congr 1
      rw [Iso.eq_inv_comp, ← reassoc_of% h3, ← MonoidalRightAction.comp_actionHomLeft,
        Iso.hom_inv_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]
    exact congrArg (fun t => t.app p) key
  let η : H ⟶ H' := ⟨φ.hom, hleft, hright⟩
  have hη : IsIso η := BimoduleFunctor.isIso_of_isIso_val η (inferInstanceAs (IsIso φ.hom))
  exact ⟨asIso η⟩

end unique

end HigherFusion
