import Canon.Lemmas.LanglandsSatake.ExteriorProduct.EffaceableHomology

/-!
# Exchanging families of exact functors with the cohomology of a derived functor

The exchange `H^i Φ (E M) ≅ E' (H^i Ψ M)` of triangulated functors with families of exact functors
`E`, `E'` is natural in the parameter of the families when the identification in degree zero is:
the connecting maps are.

## Main results

* `LanglandsSatake.nonempty_homology_exchange_natural`
-/

noncomputable section

universe w₁ w₂ w₃ w₄ v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace LanglandsSatake

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]

/-- The connecting maps are natural in the triangle. -/
theorem homologySequence_δ_naturality {T T' : Triangle (DerivedCategory C)} (φ : T ⟶ T')
    (i j : ℤ) (h : i + 1 = j) :
    HomologySequence.δ T i j h ≫ (homologyFunctor C j).map φ.hom₁ =
      (homologyFunctor C i).map φ.hom₃ ≫ HomologySequence.δ T' i j h := by
  have h1 : (1 : ℤ) + i = j := by omega
  exact ((homologyFunctor C 0).shiftMap_comp T.mor₃ φ.hom₁ i j h1).symm.trans
    ((congrArg (fun f => (homologyFunctor C 0).shiftMap f i j h1) φ.comm₃).trans
      ((homologyFunctor C 0).shiftMap_comp' φ.hom₃ T'.mor₃ i j h1))

variable {A : Type u₂} [Category.{v₂} A] [Abelian A] [HasDerivedCategory.{w₂} A]
  {A' : Type u₃} [Category.{v₃} A'] [Abelian A'] [HasDerivedCategory.{w₃} A']
  {B : Type u₄} [Category.{v₄} B] [Abelian B] [HasDerivedCategory.{w₄} B]
  {J : Type u₀} [Category.{v₀} J]
  (Φ : DerivedCategory A' ⥤ DerivedCategory C) [Φ.CommShift ℤ] [Φ.IsTriangulated]
  (Ψ : DerivedCategory A ⥤ DerivedCategory B) [Ψ.CommShift ℤ] [Ψ.IsTriangulated]
  (E : J ⥤ A ⥤ A') [∀ j, PreservesFiniteLimits (E.obj j)]
  [∀ j, PreservesFiniteColimits (E.obj j)] [∀ j, (E.obj j).Additive]
  (E' : J ⥤ B ⥤ C) [∀ j, PreservesFiniteLimits (E'.obj j)] [∀ j, (E'.obj j).Additive]
  (e : E ⋙ (Functor.whiskeringRight A A' C).obj
      (singleFunctor A' 0 ⋙ Φ ⋙ homologyFunctor C 0) ≅
    E' ⋙ (Functor.whiskeringLeft A B C).obj (singleFunctor A 0 ⋙ Ψ ⋙ homologyFunctor B 0))
  (eff : ∀ M : A, ∃ (Q : A) (π : Q ⟶ M), Epi π ∧ ∀ i : ℤ, i < 0 →
    (∀ j, IsZero ((homologyFunctor C i).obj
      (Φ.obj ((singleFunctor A' 0).obj ((E.obj j).obj Q))))) ∧
      IsZero ((homologyFunctor B i).obj (Ψ.obj ((singleFunctor A 0).obj Q))))

include e eff in
/-- **The exchange, naturally in the family.** -/
theorem nonempty_homology_exchange_natural (M : A) (n : ℕ) :
    Nonempty (E.flip.obj M ⋙ singleFunctor A' 0 ⋙ Φ ⋙ homologyFunctor C (-(n : ℤ)) ≅
      E'.flip.obj ((homologyFunctor B (-(n : ℤ))).obj
        (Ψ.obj ((singleFunctor A 0).obj M)))) := by
  induction n generalizing M with
  | zero =>
    refine ⟨NatIso.ofComponents (fun j => (e.app j).app M) fun {j j'} g => ?_⟩
    exact congrArg (fun t => t.app M) (e.hom.naturality g)
  | succ n ih =>
    obtain ⟨Q, π, _, hQ⟩ := eff M
    let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π) }
    have hS' := fun j => hS.map_of_exact (E.obj j)
    let T := fun j => Φ.mapTriangle.obj (hS' j).singleTriangle
    let U := Ψ.mapTriangle.obj hS.singleTriangle
    have hT : ∀ j, T j ∈ distTriang _ := fun j =>
      Φ.map_distinguished _ (hS' j).singleTriangle_distinguished
    have hU : U ∈ distTriang _ := Ψ.map_distinguished _ hS.singleTriangle_distinguished
    let a : ℤ := -((n + 1 : ℕ) : ℤ)
    let b : ℤ := -(n : ℤ)
    have hab : a + 1 = b := by omega
    let φ : ∀ {j j'}, (j ⟶ j') → (T j ⟶ T j') := fun {j j'} g => Φ.mapTriangle.map
      (ShortComplex.ShortExact.singleTriangle.map (hS' j) (hS' j') (S.mapNatTrans (E.map g)))
    have nδ : ∀ {j j'} (g : j ⟶ j'), HomologySequence.δ (T j) a b hab ≫
        (homologyFunctor C b).map (Φ.map ((singleFunctor A' 0).map ((E.map g).app S.X₁))) =
        (homologyFunctor C a).map (Φ.map ((singleFunctor A' 0).map ((E.map g).app S.X₃))) ≫
          HomologySequence.δ (T j') a b hab :=
      fun g => homologySequence_δ_naturality (φ g) a b hab
    obtain rfl | hn := n.eq_zero_or_pos
    · -- both are kernels of the maps in degree zero
      have : Mono (HomologySequence.δ U a b hab) :=
        (HomologySequence.exact₃ U hU a b hab).mono_g ((hQ a (by omega)).2.eq_of_src _ _)
      have hδ : ∀ j, Mono (HomologySequence.δ (T j) a b hab) := fun j =>
        (HomologySequence.exact₃ (T j) (hT j) a b hab).mono_g
          (((hQ a (by omega)).1 j).eq_of_src _ _)
      let e₁ := fun (X : A) j => (e.app j).app X
      let kΦ := fun j => (HomologySequence.exact₁ (T j) (hT j) a b hab).fIsKernel
      let kΨ := fun j => KernelFork.mapIsLimit _
        (HomologySequence.exact₁ U hU a b hab).fIsKernel (E'.obj j)
      let w := fun j => kernel.mapIso ((homologyFunctor C b).map (T j).mor₁)
        ((E'.obj j).map ((homologyFunctor B b).map U.mor₁)) (e₁ S.X₁ j) (e₁ S.X₂ j)
        ((e.app j).hom.naturality S.f)
      let θ : ∀ j, (homologyFunctor C a).obj (T j).obj₃ ≅
          (E'.obj j).obj ((homologyFunctor B a).obj U.obj₃) := fun j =>
        (kΦ j).conePointUniqueUpToIso (limit.isLimit _) ≪≫ w j ≪≫
          ((kΨ j).conePointUniqueUpToIso (limit.isLimit _)).symm
      have hθ : ∀ j, (θ j).hom ≫ (E'.obj j).map (HomologySequence.δ U a b hab) =
          HomologySequence.δ (T j) a b hab ≫ (e₁ S.X₁ j).hom := fun j => by
        have h₁ := IsLimit.conePointUniqueUpToIso_hom_comp (kΦ j) (limit.isLimit _)
          WalkingParallelPair.zero
        have h₂ := IsLimit.conePointUniqueUpToIso_inv_comp (kΨ j) (limit.isLimit _)
          WalkingParallelPair.zero
        have h₃ : (w j).hom ≫ kernel.ι _ = kernel.ι _ ≫ (e₁ S.X₁ j).hom := kernel.lift_ι _ _ _
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) h₂).trans h₃))).trans ?_
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)
      refine ⟨NatIso.ofComponents θ fun {j j'} g => ?_⟩
      refine (cancel_mono ((E'.obj j').map (HomologySequence.δ U a b hab))).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hθ j')).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (nδ g).symm).trans
        (Category.assoc _ _ _))).trans ?_
      refine (congrArg (_ ≫ ·) (congrArg (fun t => t.app S.X₁) (e.hom.naturality g))).trans ?_
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hθ j).symm).trans
        (Category.assoc _ _ _))).trans ?_
      exact (congrArg (_ ≫ ·) ((E'.map g).naturality _)).trans (Category.assoc _ _ _).symm
    · have hz : ∀ j, IsIso (HomologySequence.δ (T j) a b hab) := fun j =>
        isIso_homologySequence_δ (hT j) a b hab ((hQ a (by omega)).1 j)
          ((hQ b (by omega)).1 j)
      have hu : IsIso (HomologySequence.δ U a b hab) :=
        isIso_homologySequence_δ hU a b hab (hQ a (by omega)).2 (hQ b (by omega)).2
      let δU := @asIso _ _ _ _ _ hu
      obtain ⟨e₁⟩ := ih S.X₁
      refine ⟨NatIso.ofComponents (fun j => @asIso _ _ _ _ _ (hz j) ≪≫ e₁.app j ≪≫
        (E'.obj j).mapIso δU.symm) fun {j j'} g => ?_⟩
      change (homologyFunctor C a).map (Φ.map ((singleFunctor A' 0).map ((E.map g).app M))) ≫
          HomologySequence.δ (T j') a b hab ≫ e₁.hom.app j' ≫
            (E'.obj j').map δU.inv =
        (HomologySequence.δ (T j) a b hab ≫ e₁.hom.app j ≫
            (E'.obj j).map δU.inv) ≫
          (E'.map g).app _
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (nδ g).symm).trans
        (Category.assoc _ _ _))).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (_ ≫ ·) ?_
      refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e₁.hom.naturality g)).trans
        (Category.assoc _ _ _))).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) ((E'.map g).naturality δU.inv).symm

end LanglandsSatake

end
