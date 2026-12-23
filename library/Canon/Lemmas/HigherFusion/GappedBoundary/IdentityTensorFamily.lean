import Canon.Lemmas.HigherCat.HoCat
import Canon.TensorCat.TC.Presentation

/-!
# Identities as a family of monoidal products

An object `x` that is its own product, through a pair over `⟨2⟩` fixed by the exchange, makes
any family of identity arrows of `x` a family of monoidal products with symmetry.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace

universe w

namespace TensorCat

/-- In a category two composites of transports between the same objects agree, one with two
factors and one with three. -/
theorem eqToHom_comp_eqToHom_eq {C : Type*} [Category C] {a b c e d : C} (h₁ : a = b)
    (h₂ : b = d) (h₃ : a = c) (h₄ : c = e) (h₅ : e = d) :
    eqToHom h₁ ≫ eqToHom h₂ = eqToHom h₃ ≫ eqToHom h₄ ≫ eqToHom h₅ := by
  subst h₁ h₂ h₃ h₄
  simp

/-- If the pair `p` has both entries and fold equal to `x` and is fixed by the exchange, the
identity arrows of `x` form a family of monoidal products with their symmetry. -/
theorem isSymmetricTensorFamily_idHom {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (hA : IsSymmetricMonoidal A)
    {x : (A.obj (1 : ℕ)).Obj} (p : (A.obj (2 : ℕ)).Obj)
    (h₁ : objMap (A.map (SegalGamma.segalMorphism 2 0)) p = x)
    (h₂ : objMap (A.map (SegalGamma.segalMorphism 2 1)) p = x)
    (h₃ : objMap (A.map foldMorphism) p = x) (hs : objMap (A.map swapMorphism) p = p)
    {T : Type*} {S : T → T → Type*} {B : Type*} (l r : B → T)
    (Fm Gm Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace x x).Obj)
    (hFm : ∀ {τ τ'} (s : S τ τ'), Fm s = (A.obj (1 : ℕ)).idHom x)
    (hGm : ∀ {τ τ'} (s : S τ τ'), Gm s = (A.obj (1 : ℕ)).idHom x)
    (hKm : ∀ {τ τ'} (s : S τ τ'), Km s = (A.obj (1 : ℕ)).idHom x)
    (Fb Gb Kb : B → ((A.obj (1 : ℕ)).homSpace x x).Obj)
    (hF : ∀ β, Fb β = (A.obj (1 : ℕ)).idHom x) (hG : ∀ β, Gb β = (A.obj (1 : ℕ)).idHom x)
    (hK : ∀ β, Kb β = (A.obj (1 : ℕ)).idHom x) :
    IsSymmetricTensorFamily A (S := S) l r (fun _ => x) (fun _ => x) (fun _ => x)
      Fm Gm Km Fb Gb Kb := by
  refine ⟨hA, fun _ => hoCat.mk p, fun _ => eqToIso (congrArg hoCat.mk h₁),
    fun _ => eqToIso (congrArg hoCat.mk h₂), fun _ => eqToIso (congrArg hoCat.mk h₃),
    fun {_ _} _ => ⟨𝟙 (hoCat.mk p), ?_, ?_, ?_⟩,
    fun _ => ⟨eqToHom (congrArg hoCat.mk hs), ?_, ?_, ?_⟩⟩
  all_goals simp only [hFm, hGm, hKm, hF, hG, hK, hoCat.homMk_idHom]
  all_goals first
    | exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm)
    | exact (congrArg (· ≫ _) (eqToHom_map _ _)).trans
        (eqToHom_comp_eqToHom_eq _ (congrArg hoCat.mk h₁) _ (congrArg hoCat.mk h₂) rfl)
    | exact (congrArg (· ≫ _) (eqToHom_map _ _)).trans
        (eqToHom_comp_eqToHom_eq _ (congrArg hoCat.mk h₂) _ (congrArg hoCat.mk h₁) rfl)
    | exact (congrArg (· ≫ _) (eqToHom_map _ _)).trans
        (eqToHom_comp_eqToHom_eq _ (congrArg hoCat.mk h₃) _ (congrArg hoCat.mk h₃) rfl)

end TensorCat
