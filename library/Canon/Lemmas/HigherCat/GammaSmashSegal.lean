import Canon.HigherCat.GammaSmash
import Canon.Lemmas.HigherCat.GammaPartition

/-!
# Symmetric monoidal fold Segal spaces and the smash product on Segal's category `Γ`

The smash product `⟨l⟩ ∧ ⟨m⟩ = ⟨l m⟩` splits into `m` copies of `⟨l⟩ ∧ ⟨1⟩`, along the maps
`⟨l⟩ ∧ γ_β` for the Segal morphisms `γ_β` of `⟨m⟩`, and into `l` copies of `⟨1⟩ ∧ ⟨m⟩`, along the
maps `γ_β ∧ ⟨m⟩` for the Segal morphisms of `⟨l⟩`. Hence, for a symmetric monoidal fold Segal
space `A` whose values have Kan complexes as levels, the functor `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)` is again
symmetric monoidal, and the maps from `A(⟨l⟩ ∧ ⟨m⟩)` to the `m`-fold power of `A(⟨l⟩ ∧ ⟨1⟩)` are
levelwise weak homotopy equivalences. Smashing with `⟨1⟩` on the right is the identity functor.

## Main results

* `HigherCat.SegalGamma.smashRight_map_segalMorphism_app_comp`,
  `HigherCat.SegalGamma.smashRight_obj_map_segalMorphism_comp`: the composites of the maps
  `⟨l⟩ ∧ γ_β` and `γ_β ∧ ⟨m⟩` with Segal morphisms are Segal morphisms.
* `HigherCat.IsSymmetricMonoidal.smashRight_obj_comp`: `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)` is symmetric
  monoidal.
* `HigherCat.IsSymmetricMonoidal.isWeakEquivalence_pi_lift_smashRight_map_app`: the maps
  `A(⟨l⟩ ∧ ⟨m⟩) ⟶ A(⟨l⟩ ∧ ⟨1⟩)^m` are levelwise weak homotopy equivalences.
* `HigherCat.SegalGamma.smashRight_obj_one`: smashing with `⟨1⟩` on the right is the identity
  functor of `Γ`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace InfinityCat

namespace FinPtd

/-- Going from Segal's category `Γ` to the skeletal category of pointed finite sets and back
does not change a morphism. -/
theorem toGamma_map_ofGamma_map {m k : HigherCat.SegalGamma} (f : m ⟶ k) :
    toGamma.{u}.map (ofGamma.{u}.map f) = f := by
  have hf : toGamma.{u}.map (ofGamma.{u}.map f) = 𝟙 m ≫ f ≫ 𝟙 k :=
    Functor.congr_hom ofGamma_comp_toGamma.{u} f
  rw [hf, Category.id_comp, Category.comp_id]

/-- Going from the skeletal category of pointed finite sets to Segal's category `Γ` and back
does not change a morphism. -/
theorem ofGamma_map_toGamma_map {a b : FinPtd.{u}} (f : a ⟶ b) :
    ofGamma.{u}.map (toGamma.{u}.map f) = f := by
  have hf : ofGamma.{u}.map (toGamma.{u}.map f) = 𝟙 a ≫ f ≫ 𝟙 b :=
    Functor.congr_hom toGamma_comp_ofGamma.{u} f
  rw [hf, Category.id_comp, Category.comp_id]

/-- The functor `FinPtd.ofGamma` is injective on morphisms. -/
theorem ofGamma_map_injective {m k : HigherCat.SegalGamma} :
    Function.Injective (ofGamma.{u}.map : (m ⟶ k) → _) := by
  intro f g h
  rw [← toGamma_map_ofGamma_map f, ← toGamma_map_ofGamma_map g, h]

/-- The functor `FinPtd.ofGamma` carries the smash product of Segal's category `Γ` to the smash
product of the skeletal category of pointed finite sets. -/
theorem ofGamma_map_smash_map {a a' b b' : HigherCat.SegalGamma} (f : a ⟶ a') (g : b ⟶ b') :
    ofGamma.{0}.map (HigherCat.SegalGamma.smash.map ((f, g) : (a, b) ⟶ (a', b'))) =
      smash.{0}.map ((ofGamma.{0}.map f, ofGamma.{0}.map g) :
        (ofGamma.{0}.obj a, ofGamma.{0}.obj b) ⟶ (ofGamma.{0}.obj a', ofGamma.{0}.obj b')) :=
  ofGamma_map_toGamma_map _

end FinPtd

end InfinityCat

namespace InfinityCat

namespace FinPtd

/-- In the skeletal category of pointed finite sets, the smash product of an identity with the
pointed map `ρ^β`, followed by `ρ^γ`, is `ρ^δ` for the point `δ = (x, β)`, where `γ = (x, 0)`. -/
theorem smash_map_id_rho_comp_rho (l m : ℕ) (β : Fin m) (γ : Fin (l * 1)) :
    smash.{u}.map ((𝟙 (of l), rho.{u} m β) : (of l, of m) ⟶ (of l, of 1)) ≫ rho.{u} (l * 1) γ =
      rho.{u} (l * m) (finProdFinEquiv ((finProdFinEquiv.symm γ).1, β)) := by
  funext (i : Fin (l * m))
  change ((some (finProdFinEquiv.symm i).1).bind fun x : Fin l =>
      (rho.{u} m β (finProdFinEquiv.symm i).2).map fun y : Fin 1 => finProdFinEquiv (x, y)).bind
      (rho.{u} (l * 1) γ) = rho.{u} (l * m) _ i
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨q₁, q₂⟩, rfl⟩ := finProdFinEquiv.surjective γ
  obtain rfl : q₂ = 0 := Subsingleton.elim _ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Option.bind_some]
  unfold rho
  by_cases h₂ : p₂ = β
  · subst h₂
    rw [if_pos rfl, Option.map_some, Option.bind_some]
    by_cases h₁ : p₁ = q₁
    · subst h₁
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg, if_neg]
      · exact fun h => h₁ (congrArg Prod.fst (finProdFinEquiv.injective h))
      · exact fun h => h₁ (congrArg Prod.fst (finProdFinEquiv.injective h))
  · rw [if_neg h₂, Option.map_none, Option.bind_none, if_neg]
    exact fun h => h₂ (congrArg Prod.snd (finProdFinEquiv.injective h))

/-- In the skeletal category of pointed finite sets, the smash product of the pointed map `ρ^β`
with an identity, followed by `ρ^γ`, is `ρ^δ` for the point `δ = (β, y)`, where `γ = (0, y)`. -/
theorem smash_map_rho_id_comp_rho (j m : ℕ) (β : Fin j) (γ : Fin (1 * m)) :
    smash.{u}.map ((rho.{u} j β, 𝟙 (of m)) : (of j, of m) ⟶ (of 1, of m)) ≫ rho.{u} (1 * m) γ =
      rho.{u} (j * m) (finProdFinEquiv (β, (finProdFinEquiv.symm γ).2)) := by
  funext (i : Fin (j * m))
  change ((rho.{u} j β (finProdFinEquiv.symm i).1).bind fun x : Fin 1 =>
      (some (finProdFinEquiv.symm i).2).map fun y : Fin m => finProdFinEquiv (x, y)).bind
      (rho.{u} (1 * m) γ) = rho.{u} (j * m) _ i
  obtain ⟨⟨p₁, p₂⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨q₁, q₂⟩, rfl⟩ := finProdFinEquiv.surjective γ
  obtain rfl : q₁ = 0 := Subsingleton.elim _ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold rho
  by_cases h₁ : p₁ = β
  · subst h₁
    rw [if_pos rfl, Option.bind_some, Option.map_some, Option.bind_some]
    by_cases h₂ : p₂ = q₂
    · subst h₂
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg, if_neg]
      · exact fun h => h₂ (congrArg Prod.snd (finProdFinEquiv.injective h))
      · exact fun h => h₂ (congrArg Prod.snd (finProdFinEquiv.injective h))
  · rw [if_neg h₁, Option.bind_none, Option.bind_none, if_neg]
    exact fun h => h₁ (congrArg Prod.fst (finProdFinEquiv.injective h))

end FinPtd

end InfinityCat

namespace InfinityCat

namespace FinPtd

/-- The functor `FinPtd.ofGamma` carries the map `⟨l⟩ ∧ g` of Segal's category `Γ` to the smash
product of an identity with the image of `g`. -/
theorem ofGamma_map_smashRight_map_app {m k : HigherCat.SegalGamma} (g : m ⟶ k)
    (l : HigherCat.SegalGamma) :
    ofGamma.{0}.map ((HigherCat.SegalGamma.smashRight.map g).app l) =
      smash.{0}.map ((𝟙 (ofGamma.{0}.obj l), ofGamma.{0}.map g) :
        (ofGamma.{0}.obj l, ofGamma.{0}.obj m) ⟶ (ofGamma.{0}.obj l, ofGamma.{0}.obj k)) := by
  have h := ofGamma_map_smash_map (𝟙 l) g
  rw [CategoryTheory.Functor.map_id] at h
  exact h

/-- The functor `FinPtd.ofGamma` carries the map `f ∧ ⟨m⟩` of Segal's category `Γ` to the smash
product of the image of `f` with an identity. -/
theorem ofGamma_map_smashRight_obj_map {j k : HigherCat.SegalGamma} (f : j ⟶ k)
    (m : HigherCat.SegalGamma) :
    ofGamma.{0}.map ((HigherCat.SegalGamma.smashRight.obj m).map f) =
      smash.{0}.map ((ofGamma.{0}.map f, 𝟙 (ofGamma.{0}.obj m)) :
        (ofGamma.{0}.obj j, ofGamma.{0}.obj m) ⟶ (ofGamma.{0}.obj k, ofGamma.{0}.obj m)) := by
  have h := ofGamma_map_smash_map f (𝟙 m)
  rw [CategoryTheory.Functor.map_id] at h
  exact h

end FinPtd

end InfinityCat

namespace HigherCat

namespace SegalGamma

open InfinityCat

/-- In Segal's category `Γ`, the map `⟨l⟩ ∧ γ_β` from `⟨l⟩ ∧ ⟨m⟩` to `⟨l⟩ ∧ ⟨1⟩`, followed by the
Segal morphism of the point `(x, 1)`, is the Segal morphism of the point `(x, β)`. -/
theorem smashRight_map_segalMorphism_app_comp (l m : ℕ) (β : Fin m) (γ : Fin (l * 1)) :
    (smashRight.map (segalMorphism m β)).app (l : ℕ) ≫ segalMorphism (l * 1) γ =
      segalMorphism (l * m) (finProdFinEquiv ((finProdFinEquiv.symm γ).1, β)) := by
  apply FinPtd.ofGamma_map_injective.{0}
  have h := FinPtd.ofGamma_map_smashRight_map_app (segalMorphism m β) (l : ℕ)
  rw [FinPtd.ofGamma_map_segalMorphism] at h
  exact (FinPtd.ofGamma.{0}.map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) h (FinPtd.ofGamma_map_segalMorphism (l * 1) γ)).trans
      ((FinPtd.smash_map_id_rho_comp_rho.{0} l m β γ).trans
        (FinPtd.ofGamma_map_segalMorphism.{0} (l * m) _).symm))

/-- In Segal's category `Γ`, the map `γ_β ∧ ⟨m⟩` from `⟨j⟩ ∧ ⟨m⟩` to `⟨1⟩ ∧ ⟨m⟩`, followed by the
Segal morphism of the point `(1, y)`, is the Segal morphism of the point `(β, y)`. -/
theorem smashRight_obj_map_segalMorphism_comp (j m : ℕ) (β : Fin j) (γ : Fin (1 * m)) :
    (smashRight.obj (m : ℕ)).map (segalMorphism j β) ≫ segalMorphism (1 * m) γ =
      segalMorphism (j * m) (finProdFinEquiv (β, (finProdFinEquiv.symm γ).2)) := by
  apply FinPtd.ofGamma_map_injective.{0}
  have h := FinPtd.ofGamma_map_smashRight_obj_map (segalMorphism j β) (m : ℕ)
  rw [FinPtd.ofGamma_map_segalMorphism] at h
  exact (FinPtd.ofGamma.{0}.map_comp _ _).trans
    ((congrArg₂ (· ≫ ·) h (FinPtd.ofGamma_map_segalMorphism (1 * m) γ)).trans
      ((FinPtd.smash_map_rho_id_comp_rho.{0} j m β γ).trans
        (FinPtd.ofGamma_map_segalMorphism.{0} (j * m) _).symm))

/-- The points of `⟨l⟩ ∧ ⟨m⟩` other than the base point are the pairs of a number `β` below `m`
and a point of `⟨l⟩ ∧ ⟨1⟩` other than the base point: the pair of `β` and `(x, 1)` stands for
`(x, β)`. -/
def smashSigmaEquiv (l m : ℕ) : (Σ _ : Fin m, Fin (l * 1)) ≃ Fin (l * m) where
  toFun p := finProdFinEquiv ((finProdFinEquiv.symm p.2).1, p.1)
  invFun δ := ⟨(finProdFinEquiv.symm δ).2, finProdFinEquiv ((finProdFinEquiv.symm δ).1, 0)⟩
  left_inv := by
    rintro ⟨β, γ⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective γ
    obtain rfl : y = 0 := Subsingleton.elim _ _
    simp only [Equiv.symm_apply_apply]
  right_inv δ := by
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective δ
    simp only [Equiv.symm_apply_apply]

/-- The points of `⟨j⟩ ∧ ⟨m⟩` other than the base point are the pairs of a number `β` below `j`
and a point of `⟨1⟩ ∧ ⟨m⟩` other than the base point: the pair of `β` and `(1, y)` stands for
`(β, y)`. -/
def sigmaSmashEquiv (j m : ℕ) : (Σ _ : Fin j, Fin (1 * m)) ≃ Fin (j * m) where
  toFun p := finProdFinEquiv (p.1, (finProdFinEquiv.symm p.2).2)
  invFun δ := ⟨(finProdFinEquiv.symm δ).1, finProdFinEquiv (0, (finProdFinEquiv.symm δ).2)⟩
  left_inv := by
    rintro ⟨β, γ⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective γ
    obtain rfl : x = 0 := Subsingleton.elim _ _
    simp only [Equiv.symm_apply_apply]
  right_inv δ := by
    obtain ⟨⟨x, y⟩, rfl⟩ := finProdFinEquiv.surjective δ
    simp only [Equiv.symm_apply_apply]

/-- An identification of two objects of Segal's category `Γ` that are equal numbers is the
identity on elements. -/
theorem eqToHom_hom_toFun_val {a b : ℕ} (h : @Eq SegalGamma a b) (x : Fin (a + 1)) :
    ((eqToHom h : @Quiver.Hom SegalGamma _ a b).hom.toFun x).val = x.val := by
  subst h
  rfl

/-- The isomorphism from smashing with `⟨1⟩` on the right to the identity functor is the
identity on elements. -/
theorem smashRightOneIso_hom_app_hom_toFun_val (j : ℕ) (x : Fin (j * 1 + 1)) :
    ((smashRightOneIso.hom.app (j : ℕ)).hom.toFun x).val = x.val := by
  have h : smashRightOneIso.hom.app (j : ℕ) =
      FinPtd.gammaHom (fun i : Fin (j * 1) => some (finProdFinEquiv.symm i).1) ≫
        eqToHom (Functor.congr_obj FinPtd.ofGamma_comp_toGamma.{0} (j : ℕ)) := by
    simp only [smashRightOneIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      eqToIso.hom, eqToHom_app]
    rfl
  rw [h]
  refine (eqToHom_hom_toFun_val (a := j) (b := j)
    (Functor.congr_obj FinPtd.ofGamma_comp_toGamma.{0} (j : ℕ))
    ((FinPtd.gammaHom fun i : Fin (j * 1) => some (finProdFinEquiv.symm i).1).hom.toFun x)).trans ?_
  refine Fin.cases rfl (fun i => ?_) x
  rw [FinPtd.gammaHom_succ]
  change (finProdFinEquiv.symm i).1.val + 1 = i.val + 1
  simp [Nat.div_one]

/-- Smashing with `⟨1⟩` on the right is the identity functor of Segal's category `Γ`. -/
theorem smashRight_obj_one : smashRight.obj (1 : ℕ) = 𝟭 SegalGamma := by
  refine CategoryTheory.Functor.ext_of_iso smashRightOneIso (fun j => Nat.mul_one j) fun j => ?_
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  refine Fin.ext ?_
  exact (smashRightOneIso_hom_app_hom_toFun_val j x).trans
    (eqToHom_hom_toFun_val (Nat.mul_one j) x).symm

end SegalGamma

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Let `A` be a symmetric monoidal n-fold Segal space whose values have Kan complexes as
levels. Then `⟨j⟩ ↦ A(⟨j⟩ ∧ ⟨m⟩)` is again a symmetric monoidal n-fold Segal space, for every
`m`. -/
theorem IsSymmetricMonoidal.smashRight_obj_comp (hA : IsSymmetricMonoidal A)
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K)) (m : ℕ) :
    IsSymmetricMonoidal (SegalGamma.smashRight.obj (m : ℕ) ⋙ A) :=
  hA.comp_of_segalMorphism kA (SegalGamma.smashRight.obj (m : ℕ))
    (fun j => SegalGamma.sigmaSmashEquiv j m)
    (fun j β γ => SegalGamma.smashRight_obj_map_segalMorphism_comp j m β γ)

/-- Let `A` be a symmetric monoidal n-fold Segal space whose values have Kan complexes as
levels. For all `l` and `m`, the map from `A(⟨l⟩ ∧ ⟨m⟩)` to the `m`-fold product of
`A(⟨l⟩ ∧ ⟨1⟩)` with itself induced by the maps `⟨l⟩ ∧ γ_β`, for the `m` Segal morphisms `γ_β` of
`⟨m⟩`, is a weak homotopy equivalence in every level. -/
theorem IsSymmetricMonoidal.isWeakEquivalence_pi_lift_smashRight_map_app
    (hA : IsSymmetricMonoidal A) (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (m l : ℕ) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      (A.map ((SegalGamma.smashRight.map (SegalGamma.segalMorphism m β)).app (l : ℕ))).app K) :=
  hA.isWeakEquivalence_pi_lift_map_app kA (fun _ : Fin m => l * 1)
    (fun β => (SegalGamma.smashRight.map (SegalGamma.segalMorphism m β)).app (l : ℕ))
    (SegalGamma.smashSigmaEquiv l m)
    (fun β γ => SegalGamma.smashRight_map_segalMorphism_app_comp l m β γ) K

end HigherCat
