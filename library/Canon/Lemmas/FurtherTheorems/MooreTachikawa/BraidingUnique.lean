/-
The braiding of the category of Moore and Tachikawa.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.CotangentAutomorphism
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.MomentMap
import Canon.FurtherTheorems.MooreTachikawa.Monoidal

/-!
# The braiding of the category of Moore and Tachikawa

The exchange of the factors is the only braiding of the monoidal category `HS`.

## Main results

* `FurtherTheorems.MooreTachikawa.HS.braiding_eq_swap`: the uniqueness.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv
open HamiltonianWitness (trivialGroup)

namespace FurtherTheorems.MooreTachikawa

namespace Correspondence

variable {G H K G' H' K' : ComplexAlgebraicGroup}

/-- The source of a product may be read through a product of homomorphisms. -/
theorem prod_pullSource (X : Correspondence G H) (X' : Correspondence G' H')
    (φ : G.functions →ₐc[ℂ] K.functions) (ψ : G'.functions →ₐc[ℂ] K'.functions) :
    ((X.pullSource φ).prod (X'.pullSource ψ)).Isomorphic
      ((X.prod X').pullSource (prodMap φ ψ)) :=
  isomorphic_iff.2 ((((pullSource_toMoment φ X).tensor (pullSource_toMoment ψ X')).trans
    (prod_toMoment _ _)).isomorphic ((prod_toMoment X X').trans (pullSource_toMoment _ _))
      (fun _ ↦ Prod.ext
        (Prod.ext (congrArg toConv (pullPoint_comm (fun f ↦ (prodMap_fst φ ψ f).symm) _)) rfl)
        (Prod.ext (congrArg toConv (pullPoint_comm (fun f ↦ (prodMap_snd φ ψ f).symm) _)) rfl))
      fun _ ↦ Prod.ext
        (Prod.ext (mapLie_comm (fun f ↦ (prodMap_fst φ ψ f).symm) _) rfl)
        (Prod.ext (mapLie_comm (fun f ↦ (prodMap_snd φ ψ f).symm) _) rfl))

/-- A point of a product of groups is the product of points of the factors, in either order. -/
theorem toConv_pointMk (g : G.Point) (h : H.Point) :
    toConv (pointMk g h) = toConv (pointMk unitPoint h) * toConv (pointMk g unitPoint) ∧
      toConv (pointMk g h) = toConv (pointMk g unitPoint) * toConv (pointMk unitPoint h) := by
  have key : ∀ p q : (prodGroup G H).Point,
      g = (toConv (pointFst p) * toConv (pointFst q)).ofConv →
      h = (toConv (pointSnd p) * toConv (pointSnd q)).ofConv →
      toConv (pointMk g h) = toConv p * toConv q := fun p q hg hh ↦
    WithConv.ofConv_injective (prodGroup_algHom_ext
      (DFunLike.congr_fun ((pointFst_pointMk g h).trans (hg.trans
        (AlgHom.convMul_comp_bialgHom_distrib (toConv p) (toConv q) (fst G H)).symm)))
      (DFunLike.congr_fun ((pointSnd_pointMk g h).trans (hh.trans
        (AlgHom.convMul_comp_bialgHom_distrib (toConv p) (toConv q) (snd G H)).symm))))
  constructor <;> refine key _ _ ?_ ?_ <;> simp [toConv_unitPoint]

/-- The image of a point under a product of homomorphisms. -/
theorem pullPoint_prodMap (φ : G.functions →ₐc[ℂ] G'.functions)
    (ψ : H.functions →ₐc[ℂ] H'.functions) (p : (prodGroup G' H').Point) :
    pullPoint (prodMap φ ψ) p = pointMk (pullPoint φ (pointFst p)) (pullPoint ψ (pointSnd p)) :=
  prodGroup_algHom_ext
    (fun f ↦ (congrArg p (prodMap_fst φ ψ f)).trans
      (prodGroupLift_fst (pullPoint φ (pointFst p)) (pullPoint ψ (pointSnd p)) f).symm)
    fun f ↦ (congrArg p (prodMap_snd φ ψ f)).trans
      (prodGroupLift_snd (pullPoint φ (pointFst p)) (pullPoint ψ (pointSnd p)) f).symm

/-- A homomorphism from the trivial group has the unit as its value. -/
theorem pullPoint_trivialGroup (ε : G.functions →ₐc[ℂ] trivialGroup.functions)
    (p : trivialGroup.Point) : pullPoint ε p = unitPoint :=
  (congrArg (fun q : WithConv trivialGroup.Point ↦ pullPoint ε q.ofConv)
    (eq_one_of_trivialGroup (toConv p))).trans (pullPoint_one ε)

/-- An isomorphism that respects the source through a homomorphism only. -/
theorem Isomorphic.exists_of_pullSource {X Y : Correspondence G H}
    {φ : G.functions →ₐc[ℂ] K.functions} (h : (X.pullSource φ).Isomorphic (Y.pullSource φ)) :
    ∃ e : X.carrier ≃ₐ[ℂ] Y.carrier,
      (∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b)) ∧
      (∀ k a, e (X.source.act (pullPoint φ k) a) = Y.source.act (pullPoint φ k) (e a)) ∧
      (∀ h a, e (X.target.act h a) = Y.target.act h (e a)) ∧
      (∀ η, e (X.target.comoment η) = Y.target.comoment η) ∧
      ∀ t a, e (X.scaling.act t a) = Y.scaling.act t (e a) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.bracket, fun k a ↦ (congrArg e (DFunLike.congr_fun (pullAction_act φ X.source k)
    a).symm).trans ((he.source_act k a).trans (DFunLike.congr_fun (pullAction_act φ Y.source k) _)),
    he.target_act, he.target_comoment, he.scaling_act⟩

/-- Let the images of two homomorphisms to `K` commute and generate `K`.  A correspondence is the
cotangent bundle of `K` when it is so with its source read through either of them. -/
theorem IsCotangent.isomorphic_of_pullSource {K₁ K₂ : ComplexAlgebraicGroup}
    {C X : Correspondence K K} (hC : C.IsCotangent) {φ₁ : K.functions →ₐc[ℂ] K₁.functions}
    {φ₂ : K.functions →ₐc[ℂ] K₂.functions}
    (hcomm : ∀ a b, Commute (toConv (pullPoint φ₁ a)) (toConv (pullPoint φ₂ b)))
    (hgen : ∀ k : K.Point, ∃ a b, toConv k = toConv (pullPoint φ₁ a) * toConv (pullPoint φ₂ b))
    (h₁ : (X.pullSource φ₁).Isomorphic (C.pullSource φ₁))
    (h₂ : (X.pullSource φ₂).Isomorphic (C.pullSource φ₂)) : X.Isomorphic C := by
  obtain ⟨e, he⟩ := hC
  obtain ⟨e₁, hb₁, hs₁, ht₁, hm₁, hc₁⟩ := h₁.exists_of_pullSource
  obtain ⟨e₂, hb₂, hs₂, ht₂, hm₂, hc₂⟩ := h₂.exists_of_pullSource
  obtain ⟨k, hk⟩ := he.exists_source_act (φ := (e₁.symm.trans e₂).toAlgHom)
    (fun g x ↦ by
      obtain ⟨x, rfl⟩ := e₁.surjective x
      simp [← ht₁, ht₂])
    (fun η ↦ by simp [← hm₁, hm₂])
    fun t x ↦ by
      obtain ⟨x, rfl⟩ := e₁.surjective x
      simp [← hc₁, hc₂]
  obtain ⟨a, b, hab⟩ := hgen k
  have hk' : ∀ x, C.source.act (pullPoint φ₁ a) (C.source.act (pullPoint φ₂ b) (e₁ x)) = e₂ x :=
    fun x ↦ by
      rw [C.source.act_act, ← hab]
      exact (DFunLike.congr_fun hk (e₁ x)).symm.trans (congrArg e₂ (e₁.symm_apply_apply x))
  have hc : ∀ a b x, C.source.act (pullPoint φ₁ a) (C.source.act (pullPoint φ₂ b) x) =
      C.source.act (pullPoint φ₂ b) (C.source.act (pullPoint φ₁ a) x) := fun a b x ↦ by
    rw [C.source.act_act, C.source.act_act, (hcomm a b).eq]
  have hinv : ∀ g x, C.source.act (pointInv g) (C.source.act g x) = x := fun g x ↦ by
    rw [C.source.act_act, toConv_pointInv, inv_mul_cancel]
    exact C.source.act_unitPoint x
  let e₃ : X.carrier ≃ₐ[ℂ] C.carrier := e₁.trans (AlgEquiv.ofAlgHom (C.source.act (pullPoint φ₂ b))
    (C.source.act (pointInv (pullPoint φ₂ b))) (AlgHom.ext (C.source.act_act_pointInv _))
      (AlgHom.ext (hinv _)))
  have h₃ : ∀ x, e₃ x = C.source.act (pullPoint φ₂ b) (e₁ x) := fun x ↦ rfl
  have hbracket : ∀ x y, e₃ (X.poisson.bracket x y) = C.poisson.bracket (e₃ x) (e₃ y) :=
    fun x y ↦ by rw [h₃, h₃, h₃, ← C.source.act_bracket_apply, hb₁]
  have hsource : ∀ g x, e₃ (X.source.act g x) = C.source.act g (e₃ x) := fun g x ↦ by
    obtain ⟨a', b', hg⟩ := hgen g
    have h : ∀ {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
        (α : HamiltonianAction P K) y, α.act g y =
          α.act (pullPoint φ₁ a') (α.act (pullPoint φ₂ b') y) := fun α y ↦ by
      rw [α.act_act, ← hg]
    rw [h, h, h₃, hs₁, ← hc, ← h₃]
    refine congrArg _ ((hinv (pullPoint φ₁ a) _).symm.trans
      ((congrArg _ ?_).trans (hinv (pullPoint φ₁ a) _)))
    rw [h₃, hk', hs₂, hc, h₃, hk']
  have htarget : ∀ g x, e₃ (X.target.act g x) = C.target.act g (e₃ x) := fun g x ↦ by
    rw [h₃, h₃, ht₁, C.act_comm]
  have hscale : ∀ t x, e₃ (X.scaling.act t x) = C.scaling.act t (e₃ x) := fun t x ↦ by
    rw [h₃, h₃, hc₁, C.scale_source]
  have := C.isSymplectic.isReduced
  exact ⟨e₃, hbracket, hsource, htarget,
    map_comoment_eq C.isHolonomic hbracket hsource hscale X.scale_source_comoment
      C.scale_source_comoment,
    map_comoment_eq C.isHolonomic hbracket htarget hscale X.scale_target_comoment
      C.scale_target_comoment, hscale⟩

/-- A correspondence from a product of two groups to itself is the cotangent bundle when it is so
with either factor as its source. -/
theorem IsCotangent.isomorphic_of_factors {C X : Correspondence (prodGroup G H) (prodGroup G H)}
    (hC : C.IsCotangent) {ε : G.functions →ₐc[ℂ] trivialGroup.functions}
    {ε' : H.functions →ₐc[ℂ] trivialGroup.functions}
    (h₁ : (X.pullSource (prodMap ε (BialgHom.id ℂ H.functions))).Isomorphic
      (C.pullSource (prodMap ε (BialgHom.id ℂ H.functions))))
    (h₂ : (X.pullSource (prodMap (BialgHom.id ℂ G.functions) ε')).Isomorphic
      (C.pullSource (prodMap (BialgHom.id ℂ G.functions) ε'))) : X.Isomorphic C := by
  refine hC.isomorphic_of_pullSource (fun a b ↦ ?_) (fun k ↦ ?_) h₁ h₂
  · rw [pullPoint_prodMap, pullPoint_prodMap, pullPoint_trivialGroup, pullPoint_trivialGroup]
    exact (toConv_pointMk _ _).1.symm.trans (toConv_pointMk _ _).2
  · refine ⟨pointMk unitPoint (pointSnd k), pointMk (pointFst k) unitPoint, ?_⟩
    rw [pullPoint_prodMap, pullPoint_prodMap, pullPoint_trivialGroup, pullPoint_trivialGroup,
      pointSnd_pointMk, pointFst_pointMk]
    exact (congrArg toConv (prodGroup_algHom_ext
      (fun f ↦ (prodGroupLift_fst (pointFst k) (pointSnd k) f).symm)
      fun f ↦ (prodGroupLift_snd (pointFst k) (pointSnd k) f).symm)).trans (toConv_pointMk _ _).1

end Correspondence

namespace HS

open Correspondence

/-- A homomorphism `K → G` of groups, given on functions by `φ`, as a morphism from `K` to `G`: the
cotangent bundle of `G` with the first copy of `G` read through it. -/
def coHom {G K : HS} (φ : G.group.functions →ₐc[ℂ] K.group.functions) : K ⟶ G :=
  homMk ((cotangent G.group).pullSource φ)

theorem coHom_homMk {G H K : HS} (φ : G.group.functions →ₐc[ℂ] K.group.functions)
    (X : Correspondence G.group H.group) : coHom φ ≫ homMk X = homMk (X.pullSource φ) :=
  homMk_comp_eq.mpr (((isCotangent_cotangent G.group).isComposite_left X).pullSource φ)

theorem coHom_tensorHom {G G' K K' : HS} (φ : G.group.functions →ₐc[ℂ] K.group.functions)
    (ψ : G'.group.functions →ₐc[ℂ] K'.group.functions) :
    coHom φ ⊗ₘ coHom ψ = (coHom (prodMap φ ψ) : K ⊗ K' ⟶ G ⊗ G') := by
  rw [← Category.comp_id (coHom (prodMap φ ψ) : K ⊗ K' ⟶ G ⊗ G'), ← id_tensorHom_id]
  exact (homMk_eq.mpr (prod_pullSource _ _ φ ψ)).trans (coHom_homMk _ _).symm

theorem coHom_id (G : HS) : coHom (BialgHom.id ℂ G.group.functions) = 𝟙 G := by
  refine homMk_eq.mpr ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun k a ↦ ?_, fun _ _ ↦ rfl, fun _ ↦ rfl,
    fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact DFunLike.congr_fun (pullAction_act (BialgHom.id ℂ _) (cotangent G.group).source k) a

theorem coHom_whiskerRight {G K : HS} (φ : G.group.functions →ₐc[ℂ] K.group.functions) (H : HS) :
    coHom φ ▷ H = (coHom (prodMap φ (BialgHom.id ℂ H.group.functions)) : K ⊗ H ⟶ G ⊗ H) := by
  rw [← coHom_tensorHom, coHom_id, tensorHom_id]

theorem whiskerLeft_coHom {G K : HS} (H : HS) (φ : G.group.functions →ₐc[ℂ] K.group.functions) :
    H ◁ coHom φ = (coHom (prodMap (BialgHom.id ℂ H.group.functions) φ) : H ⊗ K ⟶ H ⊗ G) := by
  rw [← coHom_tensorHom, coHom_id, id_tensorHom]

/-- The cotangent bundle of a group as a morphism from the trivial group. -/
def free (G : HS) : 𝟙_ HS ⟶ G :=
  coHom (K := 𝟙_ HS) (Bialgebra.counitBialgHom ℂ G.group.functions)

/-- A morphism from a product of two groups to itself is the identity when it fixes the cotangent
bundle of either factor. -/
theorem eq_id_of_free {G H : HS} {f : G ⊗ H ⟶ G ⊗ H} (h₁ : free G ▷ H ≫ f = free G ▷ H)
    (h₂ : G ◁ free H ≫ f = G ◁ free H) : f = 𝟙 _ := by
  induction f using Quotient.inductionOn with | _ X
  have e₁ : free G ▷ H = _ := coHom_whiskerRight _ H
  have e₂ : G ◁ free H = _ := whiskerLeft_coHom G _
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact homMk_eq.mpr ((isCotangent_cotangent _).isomorphic_of_factors
    (homMk_eq.mp ((coHom_homMk _ X).symm.trans h₁)) (homMk_eq.mp ((coHom_homMk _ X).symm.trans h₂)))

/-- The exchange of the factors is the only braiding. -/
theorem braiding_eq_swap (b : BraidedCategory HS) (G H : HS) : b.braiding G H = swap G H := by
  have h₁ : ∀ f : 𝟙_ HS ⟶ G, f ▷ H ≫ (b.braiding G H).hom = f ▷ H ≫ (swap G H).hom := fun f ↦ by
    refine (b.braiding_naturality_left f H).trans
      (Eq.trans ?_ (symmetricCategory.braiding_naturality_left f H).symm)
    exact congrArg (· ≫ H ◁ f) ((@braiding_tensorUnit_left HS _ _ b H).trans
      (@braiding_tensorUnit_left HS _ _ symmetricCategory.toBraidedCategory H).symm)
  have h₂ : ∀ f : 𝟙_ HS ⟶ H, G ◁ f ≫ (b.braiding G H).hom = G ◁ f ≫ (swap G H).hom := fun f ↦ by
    refine (b.braiding_naturality_right G f).trans
      (Eq.trans ?_ (symmetricCategory.braiding_naturality_right G f).symm)
    exact congrArg (· ≫ f ▷ G) ((@braiding_tensorUnit_right HS _ _ b G).trans
      (@braiding_tensorUnit_right HS _ _ symmetricCategory.toBraidedCategory G).symm)
  have h := eq_id_of_free (f := (b.braiding G H).hom ≫ (swap G H).inv)
    (by rw [← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    (by rw [← Category.assoc, h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id])
  exact Iso.ext (by rw [← cancel_mono (swap G H).inv, h, Iso.hom_inv_id])

end HS

end FurtherTheorems.MooreTachikawa
