/-
The functor of an embedding of planes in planes, for planes given as embedded planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.Juxtaposition
import Canon.Lemmas.Links2.Proofs.SkeinCategory.PlaneUnion
import Canon.Published2.SkeinCategory.PlanesFunctor

/-!
# Planes in planes

An embedding of `m` planes in `n` planes induces a functor between the tuples of the skein category
of the plane, `Published2.SkeinCategory.planesFunctor`.  The functor
`RibbonGraphB.SkeinCat.inPlanesIn` of a family of embedded planes is this functor, and so is
`RibbonGraphB.configPlanesIn`, that of a configuration of smaller discs.  The operations
`RibbonGraphB.standardOps` on points are the images under it of the coupons that join points.

## Main definitions

* `Published2.Links.SkeinCategory.planeEmbedding`: the planes of an embedding, as embedded planes.
* `Published2.Links.SkeinCategory.planesEmbedding`: embedded planes as an embedding of planes.

## Main results

* `Published2.Links.SkeinCategory.planesFunctor_eq_inPlanesIn`, `inPlanesIn_eq_planesFunctor`
* `Published2.Links.SkeinCategory.configPlanesIn_eq_planesFunctor`
* `Published2.Links.SkeinCategory.eq_standardOps_iff`
-/

open CategoryTheory TopologicalSpace RibbonGraphB Canon
open FactorizationHomology.Disk2Op FactorizationHomology.Bridge
open scoped ContDiff Manifold

universe w v u

noncomputable section

namespace Published2.Links.SkeinCategory

open Published2.SkeinCategory

theorem planeEmbedding_ext {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]
    {φ ψ : PlaneEmbedding N} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  obtain ⟨_, _, _, _⟩ := φ
  obtain ⟨_, _, _, _⟩ := ψ
  obtain rfl := h
  rfl

/-- Isomorphisms between the same objects that are the same arrow are equal. -/
theorem iso_eq_of_arrow_mk_eq {E : Type*} [Category E] {X Y : E} {f g : X ≅ Y}
    (h : Arrow.mk f.hom = Arrow.mk g.hom) : f = g :=
  Iso.ext (Arrow.mk_injective X Y h)

/-- Operations are determined by their components. -/
theorem ops_ext {S : DiscSystem} {A E : Type*} [Category A] [MonoidalCategory A] [Category E]
    {V : DiscSystem.Value S A E} {O O' : DiscSystem.Ops V}
    (hr : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (e : S.Y r) (X : Fin r → A),
      O.relabelAt τ e X = O'.relabelAt τ e X)
    (hf : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin (r + 2) → A), O.fuseAt e X = O'.fuseAt e X)
    (hu : ∀ {r : ℕ} (e : S.Y (r + 1)) (X : Fin r → A), O.unitAt e X = O'.unitAt e X) :
    O = O' := by
  obtain ⟨R, F, U⟩ := O
  obtain ⟨R', F', U'⟩ := O'
  have h₁ : @R = @R' := by
    funext r τ
    exact Iso.ext (NatTrans.ext (funext fun e => NatTrans.ext (funext fun X =>
      congrArg Iso.hom (hr τ e.as X))))
  have h₂ : F = F' := funext fun r => Iso.ext (NatTrans.ext (funext fun e =>
    NatTrans.ext (funext fun X => congrArg Iso.hom (hf e.as X))))
  have h₃ : U = U' := funext fun r => Iso.ext (NatTrans.ext (funext fun e =>
    NatTrans.ext (funext fun X => congrArg Iso.hom (hu e.as X))))
  subst h₁ h₂ h₃
  rfl

/-! ### Embedded planes and embeddings of planes -/

section Embedding

variable {m n : ℕ}

/-- The map of the `i`-th plane of an embedding of planes, as an embedded plane. -/
def planeEmbedding (c : PlanesEmbedding m n) (i : Fin m) : PlaneEmbedding (ℝ × ℝ) where
  toFun := planeMap c i
  contMDiff := contMDiff_planeMap c i
  injective := planeMap_injective c i
  det_pos := det_planeMap_pos c i

variable (t : Fin m → Fin n) (κ : Fin m → PlaneEmbedding (ℝ × ℝ))
  (hκ : ∀ i i', i ≠ i' → t i = t i' → Disjoint ((κ i).range : Set (ℝ × ℝ)) (κ i').range)

/-- The embedding of planes that sends the `i`-th plane into the plane `t i` by `κ i`. -/
def planesEmbedding : PlanesEmbedding m n where
  index := t
  map i p := planeEquiv ((κ i).toFun (planeEquiv.symm p))
  smooth i := planeEquiv.contDiff.comp ((κ i).contMDiff.contDiff.comp planeEquiv.symm.contDiff)
  injective i := planeEquiv.injective.comp ((κ i).injective.comp planeEquiv.symm.injective)
  positive i p := by
    have h : HasFDerivAt (fun q => planeEquiv ((κ i).toFun (planeEquiv.symm q)))
        ((planeEquiv : ℝ × ℝ →L[ℝ] _).comp ((fderiv ℝ (κ i).toFun (planeEquiv.symm p)).comp
          (planeEquiv.symm : _ →L[ℝ] ℝ × ℝ))) p :=
      planeEquiv.hasFDerivAt.comp p
        (((((κ i).contMDiff.contDiff).differentiable (by simp)) _).hasFDerivAt.comp p
          planeEquiv.symm.hasFDerivAt)
    have hp := (κ i).det_pos (planeEquiv.symm p)
    rw [mfderiv_eq_fderiv] at hp
    rw [h.fderiv]
    exact hp.trans_eq (LinearMap.det_conj
      (fderiv ℝ (κ i).toFun (planeEquiv.symm p)).toLinearMap planeEquiv.toLinearEquiv).symm
  apart i i' h hi p q e := Set.disjoint_left.1 (hκ i i' h.ne hi) ⟨planeEquiv.symm p, rfl⟩
    ⟨planeEquiv.symm q, planeEquiv.injective e.symm⟩

theorem planeEmbedding_planesEmbedding : planeEmbedding (planesEmbedding t κ hκ) = κ :=
  funext fun i => planeEmbedding_ext <| funext fun p => by
    show planeEquiv.symm (planeEquiv ((κ i).toFun (planeEquiv.symm (planeEquiv p)))) = _
    rw [planeEquiv.symm_apply_apply, planeEquiv.symm_apply_apply]

end Embedding

/-! ### The functors -/

section Functors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {m n : ℕ}

/-- Objects inside planes do not depend on the numbering of the planes. -/
theorem comap_comp_inPlanes_eq {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N}
    {φ : Fin m → PlaneEmbedding N} {q q' : ℕ} {g : Fin q → Fin m} {g' : Fin q' → Fin m}
    (e : Fin q ≃ Fin q') (h : ∀ l, g' (e l) = g l)
    (hd : PlaneEmbedding.PairwiseDisjoint fun l => φ (g l)) (hle : ∀ l, (φ (g l)).range ≤ U)
    (hd' : PlaneEmbedding.PairwiseDisjoint fun l => φ (g' l)) (hle' : ∀ l, (φ (g' l)).range ≤ U) :
    Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)) g ⋙
        SkeinCat.inPlanes k θ hd hle =
      Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) g' ⋙ SkeinCat.inPlanes k θ hd' hle' := by
  obtain rfl : g = fun l => g' (e l) := funext fun l => (h l).symm
  exact congrArg (Pi.comap (fun _ => SkeinCat k θ (⊤ : Opens (ℝ × ℝ))) g' ⋙ ·)
    (SkeinCat.comap_comp_inPlanes k θ hd' hle' e)

/-- **The functor of an embedding of planes** puts objects and morphisms inside its planes. -/
theorem planesFunctor_eq_inPlanesIn (c : PlanesEmbedding m n) :
    planesFunctor k θ (C := C) c = SkeinCat.inPlanesIn k θ c.index (κ := planeEmbedding c)
      fun _ _ h hi => disjoint_planeImage c h hi := by
  refine congrArg Functor.pi' (funext fun j => ?_)
  have hb : Function.Bijective fun l =>
      (⟨planesInto c j l, index_planesInto c j l⟩ : {i // c.index i = j}) :=
    ⟨fun l l' h => (planesInto c j).injective (Subtype.mk.inj h), fun ⟨i, hi⟩ => by
      obtain ⟨l, rfl⟩ := (range_planesInto c j).symm.subset hi
      exact ⟨l, rfl⟩⟩
  exact comap_comp_inPlanes_eq k θ (φ := planeEmbedding c)
    ((Equiv.ofBijective _ hb).trans (planeFibre c.index j).symm)
    (fun l => congrArg Subtype.val ((planeFibre c.index j).apply_symm_apply _)) _ _ _ _

/-- **Planes inside planes.** The functor that puts objects and morphisms of copies of the plane
inside embedded planes of other copies is the functor of the embedding of planes they form. -/
theorem inPlanesIn_eq_planesFunctor (t : Fin m → Fin n) {κ : Fin m → PlaneEmbedding (ℝ × ℝ)}
    (hκ : ∀ i i', i ≠ i' → t i = t i' → Disjoint ((κ i).range : Set (ℝ × ℝ)) (κ i').range) :
    SkeinCat.inPlanesIn k θ (C := C) t hκ = planesFunctor k θ (planesEmbedding t κ hκ) := by
  have h : ∀ {κ' : Fin m → PlaneEmbedding (ℝ × ℝ)} (_ : κ' = κ)
      (hκ' : ∀ i i', i ≠ i' → t i = t i' → Disjoint ((κ' i).range : Set (ℝ × ℝ)) (κ' i').range),
      SkeinCat.inPlanesIn k θ (C := C) t hκ = SkeinCat.inPlanesIn k θ t hκ' := by
    rintro _ rfl _
    rfl
  exact (h (planeEmbedding_planesEmbedding t κ hκ) _).trans
    (planesFunctor_eq_inPlanesIn k θ (planesEmbedding t κ hκ)).symm

end Functors

/-! ### Configurations of smaller discs -/

section Configurations

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {m n : ℕ}

/-- The embedding of planes given by a configuration of smaller discs: every open disc is read as a
plane, by one diffeomorphism for all discs. -/
abbrev discsEmbedding (c : DiscConfiguration m n) : PlanesEmbedding m n :=
  planesEmbedding c.target (configPlane c) (disjoint_configPlane c)

/-- **Smaller discs.** Objects and morphisms of copies of the plane are put inside the discs of a
configuration by the functor of the embedding of planes which the configuration gives. -/
theorem configPlanesIn_eq_planesFunctor (c : DiscConfiguration m n) :
    configPlanesIn k θ (C := C) c = planesFunctor k θ (discsEmbedding c) :=
  inPlanesIn_eq_planesFunctor k θ c.target (disjoint_configPlane c)

theorem planeFamily_standardTuple (c : DiscConfiguration m 1) :
    planeFamily ((standardTuple.{w} c).postcomp (𝟙 _)) = configPlane c := by
  refine funext fun a => planeEmbedding_ext (funext fun p => ?_)
  show surfacePoint (embeddedPlane (_ ≫ 𝟙 _) (planeCoord p)) = _
  rw [Category.comp_id]
  refine (congrFun (planeMap_precomp (standardPlanes.{w}).planes c a) p).trans ?_
  show RibbonGraphB.planeMap standardPlane.{w + 1} _ = _
  rw [planeMap_standardPlane]
  rfl

/-- Smaller discs of one disc give the one entry of the functor. -/
theorem inStandardPlanes_eq_planesFunctor (c : DiscConfiguration m 1) :
    inStandardPlanes k θ (A := C) c = planesFunctor k θ (discsEmbedding c) ⋙ Pi.eval _ 0 := by
  have h : ∀ {φ : Fin m → PlaneEmbedding (ℝ × ℝ)} (_ : φ = configPlane c)
      (hφ : PlaneEmbedding.PairwiseDisjoint φ) (hle : ∀ i, (φ i).range ≤ ⊤),
      SkeinCat.inPlanes k θ (C := C) hφ hle = configPlanesIn k θ c ⋙ Pi.eval _ 0 := by
    rintro _ rfl hφ hle
    let e : Fin m ≃ {i // c.target i = 0} :=
      (Equiv.subtypeUnivEquiv fun i => Subsingleton.elim (c.target i) 0).symm
    exact comap_comp_inPlanes_eq k θ (φ := configPlane c) (g := id)
      (e.trans (planeFibre c.target 0).symm)
      (fun l => congrArg Subtype.val ((planeFibre c.target 0).apply_symm_apply (e l))) hφ hle
      (SkeinCat.pairwiseDisjoint_fibre c.target (disjoint_configPlane c) 0) fun _ => le_top
  rw [← configPlanesIn_eq_planesFunctor]
  exact h (planeFamily_standardTuple c) _ _

/-! ### Operations on points -/

variable (hθ : TensorCat.IsRibbon θ)

/-- The points at smaller discs of one disc: the points of the planes, put inside the discs. -/
theorem standardPoints_obj_eq_planesFunctor (c : DiscConfiguration m 1) (X : Fin m → C) :
    (standardPoints k θ hθ).obj c X = (planesFunctor k θ (discsEmbedding c)).obj
      (fun i => (SkeinCat.pointCoupon k θ hθ).obj (X i)) 0 :=
  Functor.congr_obj (inStandardPlanes_eq_planesFunctor k θ c)
    fun i => (SkeinCat.pointCoupon k θ hθ).obj (X i)

/-- **Operations on points.** The operations on the points at smaller discs of one disc are those
whose renumberings are identities, and which fuse two points and add a point of the unit colour by
the images of the coupons that do this in copies of the plane, under the functor of the embedding of
planes given by the discs. -/
theorem eq_standardOps_iff (O : DiscSystem.Ops (standardPoints k θ hθ (A := C))) :
    O = standardOps k θ hθ ↔
      (∀ {m : ℕ} (τ : Equiv.Perm (Fin m)) (c : DiscConfiguration m 1) (X : Fin m → C),
        Arrow.mk (O.relabelAt τ c X).hom = Arrow.mk (𝟙 ((standardPoints k θ hθ).obj c X))) ∧
      (∀ {m : ℕ} (c : DiscConfiguration (m + 1) 1) (X : Fin (m + 2) → C),
        Arrow.mk (O.fuseAt c X).hom = Arrow.mk
          ((planesFunctor k θ (discsEmbedding c)).map ((fusePlanes k θ hθ m).hom.app X) 0)) ∧
      ∀ {m : ℕ} (c : DiscConfiguration (m + 1) 1) (X : Fin m → C),
        Arrow.mk (O.unitAt c X).hom = Arrow.mk
          ((planesFunctor k θ (discsEmbedding c)).map ((unitPlanes k θ hθ m).hom.app X) 0) := by
  have h₁ := fun {m : ℕ} (c : DiscConfiguration (m + 1) 1) (X : Fin (m + 2) → C) =>
    (arrow_mk_standardOps_fuseAt k θ hθ c X).trans
      (arrow_mk_map_of_eq (inStandardPlanes_eq_planesFunctor k θ c)
        ((fusePlanes k θ hθ m).hom.app X))
  have h₂ := fun {m : ℕ} (c : DiscConfiguration (m + 1) 1) (X : Fin m → C) =>
    (arrow_mk_standardOps_unitAt k θ hθ c X).trans
      (arrow_mk_map_of_eq (inStandardPlanes_eq_planesFunctor k θ c)
        ((unitPlanes k θ hθ m).hom.app X))
  refine ⟨?_, fun ⟨hr, hf, hu⟩ => ops_ext
    (fun τ c X => iso_eq_of_arrow_mk_eq ((hr τ c X).trans
      (arrow_mk_standardOps_relabelAt k θ hθ τ c X).symm))
    (fun c X => iso_eq_of_arrow_mk_eq ((hf c X).trans (h₁ c X).symm))
    fun c X => iso_eq_of_arrow_mk_eq ((hu c X).trans (h₂ c X).symm)⟩
  rintro rfl
  exact ⟨fun τ c X => arrow_mk_standardOps_relabelAt k θ hθ τ c X, h₁, h₂⟩

end Configurations

end Published2.Links.SkeinCategory

end
