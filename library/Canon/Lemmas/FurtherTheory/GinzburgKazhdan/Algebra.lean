/-
The Hamiltonian algebras of Ginzburg and Kazhdan.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Poisson.Translation

/-!
# The algebras of Ginzburg and Kazhdan

For a Kostant slice `S` of a group `G` with semisimple Lie algebra the balanced functions on
`G^α × S`, for a finite non-empty `α`, are a Hamiltonian algebra of `G^α`.  Each group acts by left
translations of its factor, with the moment map `(g, s) ↦ s (Ad (g a)⁻¹ ξ)`.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.balancedAlgebra hehf α`: the Hamiltonian algebra.

## Main results

* `FurtherTheory.GinzburgKazhdan.balancedAlgebra_act_apply`,
  `FurtherTheory.GinzburgKazhdan.balancedAlgebra_comoment_apply`: its actions and moment maps.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra RightComodule WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- A constant has derivative zero. -/
theorem unitDerivative_const (x : G.LieAlg) (c : ℂ) :
    unitDerivative x (fun _ : PointGroup G ↦ c) = 0 := by
  rw [unitDerivative_eq (φ := fun _ ↦ c) (f := algebraMap ℂ _ c)
      fun g ↦ (AlgHom.commutes g.ofConv c).symm,
    Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]

variable [IsSemisimple ℂ G.LieAlg]
  {e h f : G.LieAlg} (hehf : IsPrincipalSl2Triple e h f) {α : Type} [DecidableEq α]

/-- The moment map of a factor has balanced values. -/
theorem bundleMoment_mem_balancedFunctions (a : α) (ξ : G.LieAlg) :
    (fun g s ↦ (bundleMoment hehf ξ).1 (g a, s)) ∈ balancedFunctions (kostantSlice hehf) α := by
  refine ⟨?_, fun s x hx g b c ↦ ?_⟩
  · obtain ⟨z, hz⟩ := bundleMap_surjective (bundleMoment hehf ξ)
    rw [← hz]
    exact bundleMap_mem_regularFunctions a z
  · suffices ∀ b, legDerivative x b (fun g s ↦ (bundleMoment hehf ξ).1 (g a, s)) g s = 0 by
      rw [this, this]
    intro b
    rcases eq_or_ne a b with rfl | hb
    · -- the field of `x` is the translation, and the moment map generates left translations
      have h₁ := bundlePoisson_linear hehf (u := 0) (by rw [lie_zero, add_zero]) hx
        (bundleMoment hehf ξ) (g a)
      have h₂ := bundlePoisson_bundleMoment hehf ξ (bundleMap _ (fibreFunction x)) (g a, s)
      simp only [bundleMap_apply, cotangentEval_fibreFunction, unitDerivative_const] at h₂
      rw [PoissonAlgebra.bracket_swap] at h₁
      refine Eq.trans (congrArg (unitDerivative x) (funext fun k ↦ ?_))
        ((neg_injective h₁).symm.trans h₂)
      simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
    · refine Eq.trans (congrArg (unitDerivative x) (funext fun k ↦ ?_))
        (unitDerivative_const x ((bundleMoment hehf ξ).1 (g a, s)))
      simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hb, mul_one]

/-- The moment map of a factor. -/
def legMomentMap (a : α) : G.LieAlg →ₗ[ℂ] balancedFunctions (kostantSlice hehf) α where
  toFun ξ := ⟨_, bundleMoment_mem_balancedFunctions hehf a ξ⟩
  map_add' ξ η := Subtype.ext (funext fun _ ↦ funext fun _ ↦
    congrFun (congrArg Subtype.val (map_add (bundleMoment hehf) ξ η)) _)
  map_smul' c ξ := Subtype.ext (funext fun _ ↦ funext fun _ ↦
    congrFun (congrArg Subtype.val (map_smul (bundleMoment hehf) c ξ)) _)

/-- The values of the moment map of a factor. -/
theorem legMomentMap_apply (a : α) (ξ : G.LieAlg) (g : α → PointGroup G) (s : kostantSlice hehf) :
    (legMomentMap hehf a ξ).1 g s = s.1 (PointDerivation.adjoint (pointInv (g a).ofConv) ξ) :=
  bundleMoment_apply hehf ξ (g a, s)

section Leg

variable (a : α) (h' : PointGroup G) {F F' : balancedFunctions (kostantSlice hehf) α}

/-- The translate of a function of the factor. -/
theorem legFunction_translate_self (hF : F'.1 = legTranslate _ a h' F.1) (g : α → PointGroup G)
    (s : kostantSlice hehf) : legFunction hehf a a g s F' =
      bundleAct hehf h' (legFunction hehf a a (Pi.mulSingle a h'⁻¹ * g) s F) :=
  Subtype.ext (funext fun y ↦ by
    rw [bundleAct_apply, legFunction_self, legFunction_self, hF, legTranslate_apply,
      mulSingle_mul_update_self])

/-- The translate as a function of another factor. -/
theorem legFunction_translate_of_ne (hF : F'.1 = legTranslate _ a h' F.1) {c : α} (hc : c ≠ a)
    (g : α → PointGroup G) (s : kostantSlice hehf) : legFunction hehf a c g s F' =
      legFunction hehf a c (Pi.mulSingle a h'⁻¹ * g) s F :=
  Subtype.ext (funext fun y ↦ by
    rw [legFunction_of_ne hehf hc, legFunction_of_ne hehf hc, hF, legTranslate_apply,
      mulSingle_mul_update_of_ne a _ hc])

/-- The moment map as a function of its factor. -/
theorem legFunction_legMomentMap_self (ξ : G.LieAlg) (g : α → PointGroup G)
    (s : kostantSlice hehf) :
    legFunction hehf a a g s (legMomentMap hehf a ξ) = bundleMoment hehf ξ :=
  Subtype.ext (funext fun y ↦ by
    rw [legFunction_self]
    change (bundleMoment hehf ξ).1 (Function.update g a y.1 a, y.2) = _
    rw [Function.update_self])

/-- The moment map as a function of another factor. -/
theorem legFunction_legMomentMap_of_ne (ξ : G.LieAlg) {c : α} (hc : c ≠ a) (g : α → PointGroup G)
    (s : kostantSlice hehf) : legFunction hehf a c g s (legMomentMap hehf a ξ) =
      algebraMap ℂ _ ((bundleMoment hehf ξ).1 (g a, s)) :=
  Subtype.ext (funext fun y ↦ by
    rw [legFunction_of_ne hehf hc]
    change (bundleMoment hehf ξ).1 (Function.update g c y.1 a, s) = _
    rw [Function.update_of_ne hc.symm]
    rfl)

end Leg

variable [Fintype α] [Nonempty α]

/-- The bracket with the moment map of a factor. -/
theorem balancedPoisson_legMomentMap (a : α) (ξ : G.LieAlg)
    (F : balancedFunctions (kostantSlice hehf) α) (g : α → PointGroup G) (s : kostantSlice hehf) :
    ((balancedPoisson hehf α).bracket (legMomentMap hehf a ξ) F).1 g s =
      ((bundlePoisson hehf).bracket (bundleMoment hehf ξ) (legFunction hehf a a g s F)).1
        (g a, s) := by
  rw [balancedPoisson_apply hehf a, Finset.sum_eq_single a (fun c _ hc ↦ ?_)
    fun h ↦ absurd (Finset.mem_univ a) h, legFunction_legMomentMap_self]
  rw [legFunction_legMomentMap_of_ne hehf a ξ hc, PoissonAlgebra.bracket_swap, bracket_algebraMap,
    neg_zero]
  rfl

/-- The Hamiltonian action of the group on a factor. -/
def legAction (a : α) : HamiltonianAction (balancedPoisson hehf α) G where
  coaction := (exists_legCoaction (S := kostantSlice hehf) a).choose
  coact_one := (exists_legCoaction a).choose_spec.1.coact_one
  coact_mul := (exists_legCoaction a).choose_spec.1.coact_mul
  act_bracket h F F' := by
    have hact := (exists_legCoaction (S := kostantSlice hehf) a).choose_spec.2 (toConv h)
    refine Subtype.ext (funext fun g ↦ funext fun s ↦ ?_)
    refine (congrFun (congrFun (hact _) g) s).trans ?_
    rw [legTranslate_apply, balancedPoisson_apply hehf a, balancedPoisson_apply hehf a]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rcases eq_or_ne c a with rfl | hc
    · rw [legFunction_translate_self hehf _ _ (hact F),
        legFunction_translate_self hehf _ _ (hact F'), bundlePoisson_bundleAct, bundleAct_apply]
      simp
    · rw [legFunction_translate_of_ne hehf _ _ (hact F) hc,
        legFunction_translate_of_ne hehf _ _ (hact F') hc]
      simp [hc]
  comoment := legMomentMap hehf a
  comoment_lie ξ η := Subtype.ext (funext fun g ↦ funext fun s ↦ by
    rw [balancedPoisson_legMomentMap, legFunction_legMomentMap_self, ← bundleMoment_lie]
    rfl)
  comoment_adjoint h ξ := Subtype.ext (funext fun g ↦ funext fun s ↦ by
    refine (congrFun (congrFun ((exists_legCoaction a).choose_spec.2 (toConv h) _) g) s).trans ?_
    have h' := congrArg (fun F ↦ F.1 (g a, s)) (bundleAct_bundleMoment hehf (toConv h) ξ)
    refine Eq.trans ?_ h'
    change (bundleMoment hehf ξ).1 _ = (bundleAct hehf (toConv h) (bundleMoment hehf ξ)).1 (g a, s)
    rw [bundleAct_apply, Pi.mul_apply, Pi.mulSingle_eq_same])
  bracket_comoment ξ F := Subtype.ext (funext fun g ↦ funext fun s ↦ by
    let χ : balancedFunctions (kostantSlice hehf) α →ₗ[ℂ] ℂ := (LinearMap.proj s).comp
      ((LinearMap.proj g).comp (balancedFunctions (kostantSlice hehf) α).val.toLinearMap)
    rw [balancedPoisson_legMomentMap, bundlePoisson_bundleMoment]
    refine Eq.trans (congrArg _ (funext fun k ↦ ?_)) (apply_formAction_toForm _ χ ξ F).symm
    refine Eq.trans ?_ (congrFun (congrFun ((exists_legCoaction a).choose_spec.2 k F) g) s).symm
    rw [legFunction_self, legTranslate_apply, mulSingle_mul_eq_update])

/-- The action of a point on a factor. -/
theorem legAction_act (a : α) (h : PointGroup G) (F : balancedFunctions (kostantSlice hehf) α) :
    ((legAction hehf a).act h.ofConv F).1 = legTranslate _ a h F.1 :=
  (congrArg Subtype.val (HamiltonianAction.act_apply _ _ _)).trans
    ((exists_legCoaction a).choose_spec.2 h F)

variable (α) in
/-- **The algebra of Ginzburg and Kazhdan.**  The balanced functions on `G^α × S` with the left
translations of the factors. -/
def balancedAlgebra : HamiltonianAlgebra fun _ : α ↦ G where
  carrier := balancedFunctions (kostantSlice hehf) α
  poisson := balancedPoisson hehf α
  action := legAction hehf
  act_comm a b hab g h F := Subtype.ext (by
    refine (legAction_act hehf a (toConv g) _).trans (Eq.trans ?_
      (legAction_act hehf b (toConv h) _).symm)
    rw [show ((legAction hehf b).act h F).1 = _ from legAction_act hehf b (toConv h) F,
      show ((legAction hehf a).act g F).1 = _ from legAction_act hehf a (toConv g) F]
    refine funext fun k ↦ funext fun s ↦ ?_
    rw [legTranslate_apply, legTranslate_apply, legTranslate_apply, legTranslate_apply, ← mul_assoc,
      ← mul_assoc, (Pi.mulSingle_commute hab _ _).eq])
  act_comoment a b hab g ξ := Subtype.ext (by
    refine (legAction_act hehf a (toConv g) _).trans (funext fun k ↦ funext fun s ↦ ?_)
    change (bundleMoment hehf ξ).1
      ((Pi.mulSingle a (toConv g)⁻¹ * k : α → PointGroup G) b, s) = _
    rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne hab.symm, one_mul]
    rfl)

/-- The points act by left translations of the factors. -/
theorem balancedAlgebra_act_apply (a : α) (k : PointGroup G)
    (F : balancedFunctions (kostantSlice hehf) α) (g : α → PointGroup G) (s : kostantSlice hehf) :
    Subtype.val (p := (· ∈ balancedFunctions (kostantSlice hehf) α))
      (((balancedAlgebra hehf α).action a).act k.ofConv F) g s = F.1 (Pi.mulSingle a k⁻¹ * g) s :=
  congrFun (congrFun (legAction_act hehf a k F) g) s

/-- The values of the moment maps. -/
theorem balancedAlgebra_comoment_apply (a : α) (ξ : G.LieAlg) (g : α → PointGroup G)
    (s : kostantSlice hehf) : Subtype.val (p := (· ∈ balancedFunctions (kostantSlice hehf) α))
      (((balancedAlgebra hehf α).action a).comoment ξ) g s =
        s.1 (PointDerivation.adjoint (pointInv (g a).ofConv) ξ) :=
  legMomentMap_apply hehf a ξ g s

end FurtherTheory.GinzburgKazhdan
