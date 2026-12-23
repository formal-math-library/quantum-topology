import Canon.ClassicalLanglands.DiscSubtuple

/-!
# Discs around tuples with repeated points

The ideal of the graphs of a tuple with repetitions lies between that of its distinct points and
a power of it, so the functions on the two discs are the same.  Hence, when every pulled back
point is one of a subtuple, the restriction to the disc of the subtuple is the change of test
scheme followed by an isomorphism.

## Main results

* `LanglandsSpectral.pow_card_graphsIdeal_le`
* `LanglandsSpectral.exists_discMap_eq_comp`
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands
open Scheme (IdealSheafData)

namespace LanglandsSpectral

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
  {x : ι → (S ⟶ X)} {x' : κ → (S' ⟶ X)} {a : S' ⟶ S} (hcov : ∀ i, ∃ j, a ≫ x i = x' j)

include hcov in
/-- A power of the ideal of the graphs of the distinct points lies in that of the repeated ones. -/
theorem pow_card_graphsIdeal_le :
    graphsIdeal x' ^ Fintype.card ι ≤ graphsIdeal (fun i => a ≫ x i) := by
  classical
  choose σ hσ using hcov
  rw [← Finset.card_univ, ← Finset.prod_const (graphsIdeal x')]
  simp only [graphsIdeal]
  refine Finset.prod_le_prod' fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ i))]
  refine fun U => ?_
  rw [IdealSheafData.ideal_mul, Pi.mul_apply]
  simp only [hσ]
  exact Ideal.mul_le_left

variable [IsSeparated X.hom] (h : IsSubtuple a x x')

variable [IsAffineHom a.left]

omit [IsSeparated X.hom] [IsAffineHom a.left] in
/-- Functions pulled back along a composite of inclusions of neighbourhoods that is a transition
map are the restricted functions. -/
theorem appTop_comp_eq_map (x : ι → (S ⟶ X)) {n N : ℕ} (hn : n ≤ N) {Z : Scheme.{u}}
    (f : Z ⟶ (graphsNeighbourhood x).obj N) (g : (graphsNeighbourhood x).obj n ⟶ Z)
    (h : g ≫ f ≫ (graphsIdeal x ^ (N + 1)).subschemeι = (graphsIdeal x ^ (n + 1)).subschemeι) :
    f.appTop ≫ g.appTop =
      ((graphsNeighbourhood x).op ⋙ Scheme.Γ).map (homOfLE hn).op := by
  have e : g ≫ f = (graphsNeighbourhood x).map (homOfLE hn) := by
    refine (cancel_mono (graphsIdeal x ^ (N + 1)).subschemeι).mp ?_
    refine ((Category.assoc _ _ _).trans h).trans ?_
    exact (IdealSheafData.inclusion_subschemeι _).symm
  rw [← Scheme.Hom.comp_appTop, e]
  rfl

omit [IsSeparated X.hom] [IsAffineHom a.left] in
/-- Ideals of the graphs that contain powers of each other define one ring of the disc. -/
theorem isIso_limMap_of_le {y : ι → (S' ⟶ X)}
    (inc : graphsNeighbourhood x' ⟶ graphsNeighbourhood y)
    (hinc : ∀ n, inc.app n ≫ (graphsIdeal y ^ (n + 1)).subschemeι =
      (graphsIdeal x' ^ (n + 1)).subschemeι) (m : ℕ) (hm : 0 < m)
    (hge : ∀ n, graphsIdeal x' ^ (m * (n + 1) + 1) ≤ graphsIdeal y ^ (n + 1)) :
    IsIso (limMap (Functor.whiskerRight (NatTrans.op inc) Scheme.Γ) :
      limit ((graphsNeighbourhood y).op ⋙ Scheme.Γ) ⟶
        limit ((graphsNeighbourhood x').op ⋙ Scheme.Γ)) := by
  have hι : ∀ n : ℕ, n ≤ m * (n + 1) := fun n =>
    (Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ hm)
  let c : Cone ((graphsNeighbourhood y).op ⋙ Scheme.Γ) :=
    { pt := limit ((graphsNeighbourhood x').op ⋙ Scheme.Γ)
      π :=
        { app := fun n => limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ)
            (op (m * (n.unop + 1))) ≫ (IdealSheafData.inclusion (hge n.unop)).appTop
          naturality := fun n l f => by
            have hml : m * (n.unop + 1) ≥ m * (l.unop + 1) :=
              Nat.mul_le_mul_left m (Nat.add_le_add_right (leOfHom f.unop) 1)
            refine (Category.id_comp _).trans ?_
            refine (congrArg (· ≫ (IdealSheafData.inclusion (hge l.unop)).appTop)
              (limit.w ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (homOfLE hml).op).symm).trans ?_
            refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
            refine congrArg (_ ≫ ·) ?_
            refine (Scheme.Hom.comp_appTop (IdealSheafData.inclusion (hge l.unop))
              ((graphsNeighbourhood x').map (homOfLE hml))).symm.trans (Eq.trans ?_
              (Scheme.Hom.comp_appTop ((graphsNeighbourhood y).map f.unop)
                (IdealSheafData.inclusion (hge n.unop))))
            refine congrArg Scheme.Hom.appTop ?_
            refine (cancel_mono (graphsIdeal x' ^ (m * (n.unop + 1) + 1)).subschemeι).mp ?_
            simp [graphsNeighbourhood] } }
  obtain ⟨ψ, hψ', hψ⟩ : ∃ ψ : limit ((graphsNeighbourhood y).op ⋙ Scheme.Γ) ⟶
      limit ((graphsNeighbourhood x').op ⋙ Scheme.Γ),
      ψ = limMap (Functor.whiskerRight (NatTrans.op inc) Scheme.Γ) ∧
      ∀ n : ℕᵒᵖ, ψ ≫ limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ) n =
        limit.π ((graphsNeighbourhood y).op ⋙ Scheme.Γ) n ≫ (inc.app n.unop).appTop :=
    ⟨_, rfl, fun n => limMap_π _ n⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : limit ((graphsNeighbourhood x').op ⋙ Scheme.Γ) ⟶
      limit ((graphsNeighbourhood y).op ⋙ Scheme.Γ),
      ∀ n : ℕᵒᵖ, φ ≫ limit.π ((graphsNeighbourhood y).op ⋙ Scheme.Γ) n =
        limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (op (m * (n.unop + 1))) ≫
          (IdealSheafData.inclusion (hge n.unop)).appTop :=
    ⟨limit.lift _ c, fun n => limit.lift_π c n⟩
  rw [← hψ']
  refine ⟨⟨φ, limit.hom_ext fun n => ?_, limit.hom_ext fun n => ?_⟩⟩
  · refine (Category.assoc _ _ _).trans (((congrArg (ψ ≫ ·) (hφ n)).trans ?_).trans
      (Category.id_comp _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (IdealSheafData.inclusion (hge n.unop)).appTop) (hψ (op (m * (n.unop + 1))))).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      (limit.w ((graphsNeighbourhood y).op ⋙ Scheme.Γ) (homOfLE (hι n.unop)).op))
    refine congrArg (limit.π ((graphsNeighbourhood y).op ⋙ Scheme.Γ)
      (op (m * (n.unop + 1))) ≫ ·) ?_
    exact appTop_comp_eq_map y (hι n.unop) _ _ ((congrArg (_ ≫ ·) (hinc _)).trans
      (IdealSheafData.inclusion_subschemeι _))
  · refine (Category.assoc _ _ _).trans (((congrArg (φ ≫ ·) (hψ n)).trans ?_).trans
      (Category.id_comp _).symm)
    refine (Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ (inc.app n.unop).appTop) (hφ n)).trans ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      (limit.w ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (homOfLE (hι n.unop)).op))
    refine congrArg (limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ)
      (op (m * (n.unop + 1))) ≫ ·) ?_
    exact appTop_comp_eq_map x' (hι n.unop) _ _ ((congrArg (_ ≫ ·)
      (IdealSheafData.inclusion_subschemeι _)).trans (hinc _))

omit [IsSeparated X.hom] [IsAffineHom a.left] in
/-- A composite of maps of systems induces the composite of the maps of limits. -/
theorem limMap_eq_comp {F₁ F₂ F₃ : ℕᵒᵖ ⥤ CommRingCat.{u}} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (γ : F₁ ⟶ F₃)
    (h : ∀ n, γ.app n = α.app n ≫ β.app n) : limMap γ = limMap α ≫ limMap β := by
  refine limit.hom_ext fun n => ?_
  simp [h]

include hcov h in
/-- **Restriction to a subtuple of all the points is a change of test scheme and an
isomorphism.** -/
theorem exists_discMap_eq_comp :
    ∃ h' : IsSubtuple (𝟙 S') (fun i => a ≫ x i) x',
      IsIso h'.discMap ∧ h.discMap = discRingMap a x ≫ h'.discMap := by
  let y : ι → (S' ⟶ X) := fun i => a ≫ x i
  have h' : IsSubtuple (𝟙 S') y x' :=
    ⟨h.1, fun j => (h.2 j).imp fun i hi => (Category.id_comp _).trans hi⟩
  have hge : ∀ n, graphsIdeal x' ^ ((Fintype.card ι + 1) * (n + 1) + 1) ≤
      graphsIdeal y ^ (n + 1) := fun n =>
    le_trans (le_trans (fun U => by
      simpa using Ideal.pow_le_pow_right (show Fintype.card ι * (n + 1) ≤
        (Fintype.card ι + 1) * (n + 1) + 1 from
          (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.le_succ _)))
      (pow_mul (graphsIdeal x') _ (n + 1)).le) (pow_le_pow_left' (pow_card_graphsIdeal_le hcov) _)
  have hid : testMap (X := X) (𝟙 S') = 𝟙 _ := by apply pullback.hom_ext <;> simp [testMap]
  have hinc : ∀ n, h'.neighbourhoodMap.app n ≫ (graphsIdeal y ^ (n + 1)).subschemeι =
      (graphsIdeal x' ^ (n + 1)).subschemeι := fun n =>
    (h'.neighbourhoodMap_ι n).trans ((congrArg (_ ≫ ·) hid).trans (Category.comp_id _))
  refine ⟨h', isIso_limMap_of_le h'.neighbourhoodMap hinc _ (Nat.succ_pos _) hge,
    limMap_eq_comp _ _ _ fun n => ?_⟩
  have e : h.neighbourhoodMap.app n.unop =
      h'.neighbourhoodMap.app n.unop ≫ (graphsNeighbourhoodMap a x).app n.unop := by
    refine (cancel_mono (graphsIdeal x ^ (n.unop + 1)).subschemeι).mp ?_
    refine (h.neighbourhoodMap_ι n.unop).trans (Eq.symm ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (h'.neighbourhoodMap.app n.unop ≫ ·)
      (IdealSheafData.subschemeMap_subschemeι _ _ _
        (graphsIdeal_pow_le_map a x (n.unop + 1)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ testMap a) (hinc _))
  exact (congrArg Scheme.Hom.appTop e).trans (Scheme.Hom.comp_appTop _ _)

end LanglandsSpectral
