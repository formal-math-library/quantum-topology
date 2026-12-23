/-
Field theories on linked bordisms, of the proofs and official.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Linked
import Canon.Lemmas.Links2.Proofs.ExtendedSurface.Surface
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join
import Canon.Other.Proofs.TQFT.Weighted.FieldTheory
import Canon.Published2.LinkedBordism.FieldTheory

/-!
# Field theories on linked bordisms

`Canon.LinkedFieldTheory` and the official `Published2.LinkedFieldTheory` are both a symmetric
monoidal functor from the extended surfaces and the classes of linked bordisms to modules, with
given state modules.  As the extended surfaces and the classes of linked bordisms of the proofs are
the official ones, the theories are the same.

The extended surface `(M.sum N).toOther` of the proofs is equal to the disjoint union of `M.toOther`
and `N.toOther`, but not by definition; the state modules of equal surfaces are identified by
`LinearEquiv.cast`.

## Main definition

* `Published2.Links.LinkedFieldTheory.theoryEquiv`: the bijection between the two types of theories.
  It keeps the maps of the linked bordisms, by `theoryEquiv_map`, the isomorphisms for disjoint
  unions, by `theoryEquiv_tensor`, and that for the empty surface, by `theoryEquiv_unit`.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB BordismB.ExtendedSurface

noncomputable section

namespace Published2.Links.LinkedFieldTheory

open Published2.Links.LinkedBordism (toProofs toProofs_comp toProofs_sum toProofs_mappingCylinder
  isEquivalent_toProofs_iff exists_isEquivalent_toProofs)

variable {k : Type*} [CommRing k] {V : Canon.ExtendedSurface → Type*}
  [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)]

/-! ### Equal surfaces -/

section Cast

variable {S S' T T' U : Canon.ExtendedSurface}

variable (k V) in
/-- The identification of the state modules of equal surfaces. -/
abbrev castEquiv (h : S = T) : V S ≃ₗ[k] V T :=
  LinearEquiv.cast h

/-- Two identifications in a row are one. -/
theorem castEquiv_castEquiv (h : S = T) (h' : T = U) (v : V S) :
    castEquiv k V h' (castEquiv k V h v) = castEquiv k V (h.trans h') v := by
  subst h h'
  rfl

variable (m : ∀ {S T : Canon.ExtendedSurface}, Canon.LinkedBordism S T → (V S →ₗ[k] V T))
  (t : ∀ S S' : Canon.ExtendedSurface, V S ⊗[k] V S' ≃ₗ[k] V (S.disjointUnion S'))

/-- The map of a linked bordism that is read between equal surfaces. -/
theorem map_castEquiv (hS : S = S') (hT : T = T') (x : Canon.LinkedBordism S T) (v : V S') :
    m x (castEquiv k V hS.symm v) =
      castEquiv k V hT.symm (m (cast (congrArg₂ Canon.LinkedBordism hS hT) x) v) := by
  subst hS hT
  rfl

/-- The map of a cylinder that is read between equal surfaces. -/
theorem map_cylinder_castEquiv (hS : S = S') (hT : T = T')
    (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg : Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation g)
    (g' : S'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier)
    (hg' : Canon.IsOrientationPreserving S'.surface.orientation T'.surface.orientation g')
    (h : ∀ x y, HEq x y → HEq (g x) (g' y)) (v : V S') :
    m (Canon.LinkedBordism.cylinder g hg) (castEquiv k V hS.symm v) =
      castEquiv k V hT.symm (m (Canon.LinkedBordism.cylinder g' hg') v) := by
  subst hS hT
  obtain rfl : g = g' := Diffeomorph.ext fun x => eq_of_heq (h x x HEq.rfl)
  rfl

/-- The isomorphism for a disjoint union whose first surface is replaced by an equal one. -/
theorem tensor_castEquiv_left (h : S = S') (v : V S) (w : V T) :
    t S' T (castEquiv k V h v ⊗ₜ w) =
      castEquiv k V (congrArg (fun P => P.disjointUnion T) h) (t S T (v ⊗ₜ w)) := by
  subst h
  rfl

/-- The isomorphism for a disjoint union whose second surface is replaced by an equal one. -/
theorem tensor_castEquiv_right (h : T = T') (v : V S) (w : V T) :
    t S T' (v ⊗ₜ castEquiv k V h w) =
      castEquiv k V (congrArg (fun P => S.disjointUnion P) h) (t S T (v ⊗ₜ w)) := by
  subst h
  rfl

/-- Every extended surface of the proofs is an official one. -/
theorem surjective_toOther : Function.Surjective BordismB.ExtendedSurface.toOther :=
  ExtendedSurface.equiv.surjective

/-- The disjoint union of three surfaces, the first two taken together first. -/
theorem toOther_sum_sum (M N P : BordismB.ExtendedSurface) :
    ((M.sum N).sum P).toOther = (M.toOther.disjointUnion N.toOther).disjointUnion P.toOther := by
  rw [toOther_sum, toOther_sum]

/-- The disjoint union of three surfaces, the last two taken together first. -/
theorem toOther_sum_sum' (M N P : BordismB.ExtendedSurface) :
    (M.sum (N.sum P)).toOther = M.toOther.disjointUnion (N.toOther.disjointUnion P.toOther) := by
  rw [toOther_sum, toOther_sum]

/-- The disjoint union with the empty surface on the right. -/
theorem toOther_sum_empty (M : BordismB.ExtendedSurface) :
    (M.sum .empty).toOther = M.toOther.disjointUnion .empty := by
  rw [toOther_sum, toOther_empty]

/-- The disjoint union with the empty surface on the left. -/
theorem toOther_empty_sum (M : BordismB.ExtendedSurface) :
    (BordismB.ExtendedSurface.empty.sum M).toOther =
      Canon.ExtendedSurface.empty.disjointUnion M.toOther := by
  rw [toOther_sum, toOther_empty]

end Cast

/-! ### The data of a theory at the official surfaces -/

section Data

variable (m : ∀ {S T : Canon.ExtendedSurface}, Canon.LinkedBordism S T → (V S →ₗ[k] V T))
  (hm : ∀ {S T : Canon.ExtendedSurface} {X Y : Canon.LinkedBordism S T}, X.IsEquivalent Y →
    m X = m Y)
  (t : ∀ S S' : Canon.ExtendedSurface, V S ⊗[k] V S' ≃ₗ[k] V (S.disjointUnion S'))
  {M N P M' N' : BordismB.ExtendedSurface}

/-- The isomorphism for the disjoint union of two official surfaces. -/
def tensorAt (M N : BordismB.ExtendedSurface) :
    V M.toOther ⊗[k] V N.toOther ≃ₗ[k] V (M.sum N).toOther :=
  (t M.toOther N.toOther).trans (castEquiv k V (toOther_sum M N).symm)

/-- The isomorphism for the disjoint union of two official surfaces is that of the proofs. -/
theorem tensorAt_apply (z : V M.toOther ⊗[k] V N.toOther) :
    tensorAt t M N z = castEquiv k V (toOther_sum M N).symm (t M.toOther N.toOther z) :=
  rfl

/-- The isomorphism for three surfaces, the first two taken together first. -/
theorem tensorAt_tensorAt (w : V M.toOther ⊗[k] V N.toOther) (z : V P.toOther) :
    tensorAt t (M.sum N) P (tensorAt t M N w ⊗ₜ z) =
      castEquiv k V (toOther_sum_sum M N P).symm (t _ _ (t _ _ w ⊗ₜ z)) := by
  rw [tensorAt_apply, tensorAt_apply, tensor_castEquiv_left, castEquiv_castEquiv]

/-- The isomorphism for three surfaces, the last two taken together first. -/
theorem tensorAt_tensorAt' (x : V M.toOther) (w : V N.toOther ⊗[k] V P.toOther) :
    tensorAt t M (N.sum P) (x ⊗ₜ tensorAt t N P w) =
      castEquiv k V (toOther_sum_sum' M N P).symm (t _ _ (x ⊗ₜ t _ _ w)) := by
  rw [tensorAt_apply, tensorAt_apply, tensor_castEquiv_right, castEquiv_castEquiv]

include hm

/-- The map of a disjoint union of official linked bordisms. -/
theorem map_sum_tensorAt (W : Published2.LinkedBordism M N) (W' : Published2.LinkedBordism M' N')
    (z : V M.toOther ⊗[k] V M'.toOther) :
    m (toProofs (W.sum W')) (tensorAt t M M' z) =
      castEquiv k V (toOther_sum N N').symm (m ((toProofs W).sum (toProofs W')) (t _ _ z)) := by
  rw [tensorAt_apply, map_castEquiv m (toOther_sum M M') (toOther_sum N N'),
    hm (toProofs_sum W W')]

/-- The map of an official mapping cylinder that is read between equal surfaces. -/
theorem map_mappingCylinder_castEquiv {S T : Canon.ExtendedSurface} (hS : M.toOther = S)
    (hT : N.toOther = T) (g : M.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.surface.carrier)
    (hg : M.surface.orientation.Preserves N.surface.orientation g)
    (g' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hg' : Canon.IsOrientationPreserving S.surface.orientation T.surface.orientation g')
    (h : ∀ x y, HEq x y → HEq (g x) (g' y)) (v : V S) :
    m (toProofs (Published2.LinkedBordism.mappingCylinder g hg)) (castEquiv k V hS.symm v) =
      castEquiv k V hT.symm (m (Canon.LinkedBordism.cylinder g' hg') v) := by
  rw [← hm (toProofs_mappingCylinder g hg)]
  exact map_cylinder_castEquiv m hS hT _ _ _ _ h v

/-- The map of the official exchange of two surfaces. -/
theorem map_sumComm_tensorAt (z : V M.toOther ⊗[k] V N.toOther) :
    m (toProofs (Published2.LinkedBordism.mappingCylinder (M := M.sum N) (N := N.sum M)
        (ClosedOrientedManifold.sumComm M.surface N.surface)
        (ClosedOrientedManifold.preserves_sumComm M.surface N.surface)))
      (tensorAt t M N z) =
    castEquiv k V (toOther_sum N M).symm
      (m (Canon.LinkedBordism.cylinder (S := M.toOther.disjointUnion N.toOther)
        (T := N.toOther.disjointUnion M.toOther)
        (Diffeomorph.sumComm (𝓡 2) M.toOther.surface.carrier ∞ N.toOther.surface.carrier)
        (Canon.isOrientationPreserving_sumComm _ _ (n := ∞))) (t _ _ z)) := by
  refine map_mappingCylinder_castEquiv m hm (M := M.sum N) (N := N.sum M) (toOther_sum M N)
    (toOther_sum N M) _ _ _ _ (fun a b h => ?_) _
  obtain rfl := eq_of_heq h
  rcases a with a | a <;> exact HEq.rfl

/-- The map of the official reassociation of three surfaces. -/
theorem map_sumAssoc_tensorAt (w : V M.toOther ⊗[k] V N.toOther) (z : V P.toOther) :
    m (toProofs (Published2.LinkedBordism.mappingCylinder (M := (M.sum N).sum P)
        (N := M.sum (N.sum P))
        (ClosedOrientedManifold.sumAssoc M.surface N.surface P.surface)
        (ClosedOrientedManifold.preserves_sumAssoc M.surface N.surface P.surface)))
      (tensorAt t (M.sum N) P (tensorAt t M N w ⊗ₜ z)) =
    castEquiv k V (toOther_sum_sum' M N P).symm
      (m (Canon.LinkedBordism.cylinder
        (S := (M.toOther.disjointUnion N.toOther).disjointUnion P.toOther)
        (T := M.toOther.disjointUnion (N.toOther.disjointUnion P.toOther))
        (Diffeomorph.sumAssoc (𝓡 2) M.toOther.surface.carrier ∞ N.toOther.surface.carrier
          P.toOther.surface.carrier)
        (Canon.isOrientationPreserving_sumAssoc _ _ _ (n := ∞) (by simp)))
          (t _ _ (t _ _ w ⊗ₜ z))) := by
  rw [tensorAt_tensorAt]
  refine map_mappingCylinder_castEquiv m hm (M := (M.sum N).sum P) (N := M.sum (N.sum P))
    (toOther_sum_sum M N P) (toOther_sum_sum' M N P) _ _ _ _ (fun a b h => ?_) _
  obtain rfl := eq_of_heq h
  rcases a with (a | a) | a <;> exact HEq.rfl

/-- The map of the official removal of an empty surface on the right. -/
theorem map_sumEmpty_tensorAt (x : V M.toOther) (v : V .empty) :
    m (toProofs (Published2.LinkedBordism.mappingCylinder (M := M.sum .empty) (N := M)
        (ClosedOrientedManifold.sumEmpty M.surface)
        (ClosedOrientedManifold.preserves_sumEmpty M.surface)))
      (tensorAt t M .empty (x ⊗ₜ castEquiv k V toOther_empty.symm v)) =
    m (Canon.LinkedBordism.cylinder (S := M.toOther.disjointUnion .empty) (T := M.toOther)
        (Diffeomorph.sumEmpty (𝓡 2) M.toOther.surface.carrier
          (M' := Canon.ExtendedSurface.empty.surface.carrier) ∞)
        (Canon.isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))) (t _ _ (x ⊗ₜ v)) := by
  rw [tensorAt_apply, tensor_castEquiv_right, castEquiv_castEquiv]
  refine map_mappingCylinder_castEquiv m hm (M := M.sum .empty) (N := M)
    (toOther_sum_empty M) rfl _ _ _ _ (fun a b h => ?_) _
  obtain rfl := eq_of_heq h
  rcases a with a | a
  · exact HEq.rfl
  · exact isEmptyElim a

/-- The map of the official removal of an empty surface on the left: exchange the surfaces and
remove the empty one on the right. -/
theorem map_emptySum_tensorAt
    (hc : ∀ {S T U : Canon.ExtendedSurface} (X : Canon.LinkedBordism S T)
      (Y : Canon.LinkedBordism T U), m (X.comp Y) = (m Y).comp (m X))
    (v : V .empty) (x : V M.toOther) :
    m (toProofs (Published2.LinkedBordism.mappingCylinder
        (M := BordismB.ExtendedSurface.empty.sum M) (N := M)
        (ClosedOrientedManifold.emptySum M.surface)
        (ClosedOrientedManifold.preserves_emptySum M.surface)))
      (tensorAt t .empty M (castEquiv k V toOther_empty.symm v ⊗ₜ x)) =
    m (Canon.LinkedBordism.cylinder (S := M.toOther.disjointUnion .empty) (T := M.toOther)
        (Diffeomorph.sumEmpty (𝓡 2) M.toOther.surface.carrier
          (M' := Canon.ExtendedSurface.empty.surface.carrier) ∞)
        (Canon.isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp)))
      (m (Canon.LinkedBordism.cylinder (S := Canon.ExtendedSurface.empty.disjointUnion M.toOther)
        (T := M.toOther.disjointUnion .empty)
        (Diffeomorph.sumComm (𝓡 2) Canon.ExtendedSurface.empty.surface.carrier ∞
          M.toOther.surface.carrier)
        (Canon.isOrientationPreserving_sumComm _ _ (n := ∞))) (t _ _ (v ⊗ₜ x))) := by
  rw [tensorAt_apply, tensor_castEquiv_left, castEquiv_castEquiv, ← LinearMap.comp_apply, ← hc,
    hm (Canon.LinkedBordism.cylinder_comp_cylinder
      (S := Canon.ExtendedSurface.empty.disjointUnion M.toOther)
      (T := M.toOther.disjointUnion Canon.ExtendedSurface.empty)
      _ (Canon.isOrientationPreserving_sumComm _ _ (n := ∞))
      _ (Canon.isOrientationPreserving_sumEmpty _ _ (n := ∞) (by simp))
      (Canon.ExtendedSurface.preservesLagrangian_sumEmpty _))]
  refine map_mappingCylinder_castEquiv m hm (M := BordismB.ExtendedSurface.empty.sum M) (N := M)
    (toOther_empty_sum M) rfl _ _ _ _ (fun a b h => ?_) _
  obtain rfl := eq_of_heq h
  rcases a with a | a
  · exact isEmptyElim a
  · exact HEq.rfl

end Data

/-! ### From the proofs to the official theories -/

/-- A theory of the proofs as an official theory, with the same state modules. -/
def official (F : Canon.LinkedFieldTheory k V) :
    Published2.LinkedFieldTheory k fun M => V M.toOther where
  finite M := F.finite M.toOther
  map W := F.map (toProofs W)
  tensor := tensorAt F.tensor
  unit := (castEquiv k V toOther_empty).trans F.unit
  map_congr h := F.map_congr (isEquivalent_toProofs_iff.2 h)
  map_comp W₁ W₂ := (F.map_congr (toProofs_comp W₁ W₂)).symm.trans (F.map_comp _ _)
  map_cylinder M := (F.map_congr (toProofs_mappingCylinder _ _)).symm.trans (F.map_id M.toOther)
  map_sum W W' x y := (map_sum_tensorAt F.map F.map_congr F.tensor W W' _).trans
    (congrArg _ (LinearMap.congr_fun (F.map_sum (toProofs W) (toProofs W')) (x ⊗ₜ y)))
  map_associator M N P x y z := (map_sumAssoc_tensorAt F.map F.map_congr F.tensor _ z).trans
    ((congrArg _ (F.map_sumAssoc _ _ _ x y z)).trans (tensorAt_tensorAt' F.tensor x _).symm)
  map_leftUnitor M v x := by
    obtain ⟨v, rfl⟩ := (castEquiv k V toOther_empty.symm).surjective v
    refine (map_emptySum_tensorAt F.map F.map_congr F.tensor F.map_comp v x).trans ?_
    rw [F.map_sumComm, F.map_sumEmpty, LinearEquiv.trans_apply, castEquiv_castEquiv]
    rfl
  map_rightUnitor M x v := by
    obtain ⟨v, rfl⟩ := (castEquiv k V toOther_empty.symm).surjective v
    refine (map_sumEmpty_tensorAt F.map F.map_congr F.tensor x v).trans ?_
    rw [F.map_sumEmpty, LinearEquiv.trans_apply, castEquiv_castEquiv]
    rfl
  map_braiding M N x y := (map_sumComm_tensorAt F.map F.map_congr F.tensor _).trans
    (congrArg _ (F.map_sumComm _ _ x y))

/-- Different theories of the proofs are different official theories. -/
theorem injective_official : Function.Injective (official (k := k) (V := V)) := by
  intro F F' h
  have hmap : @Canon.LinkedFieldTheory.map k _ V _ _ F =
      @Canon.LinkedFieldTheory.map k _ V _ _ F' := by
    funext S T X
    obtain ⟨M, rfl⟩ := surjective_toOther S
    obtain ⟨N, rfl⟩ := surjective_toOther T
    obtain ⟨W, hW⟩ := exists_isEquivalent_toProofs X
    rw [F.map_congr hW, F'.map_congr hW]
    exact congrArg (fun Z => Z.map W) h
  have htensor : F.tensor = F'.tensor := by
    funext S S'
    obtain ⟨M, rfl⟩ := surjective_toOther S
    obtain ⟨N, rfl⟩ := surjective_toOther S'
    refine LinearEquiv.ext fun z => (castEquiv k V (toOther_sum M N).symm).injective ?_
    exact congrArg (fun Z => Z.tensor M N z) h
  have hunit : F.unit = F'.unit := LinearEquiv.ext fun z => by
    obtain ⟨z, rfl⟩ := (castEquiv k V toOther_empty).surjective z
    exact congrArg (fun Z => Z.unit z) h
  cases F
  cases F'
  congr

/-! ### From the official theories to the proofs -/

/-- Official theories with the same maps and isomorphisms are equal. -/
theorem ext {V : BordismB.ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module k (V S)]
    {Z Z' : Published2.LinkedFieldTheory k V}
    (hmap : ∀ {M N : BordismB.ExtendedSurface} (W : Published2.LinkedBordism M N),
      Z.map W = Z'.map W) (htensor : Z.tensor = Z'.tensor) (hunit : Z.unit = Z'.unit) : Z = Z' := by
  have h : @Published2.LinkedFieldTheory.map k _ V _ _ Z =
      @Published2.LinkedFieldTheory.map k _ V _ _ Z' :=
    funext fun M => funext fun N => funext fun W => hmap W
  cases Z
  cases Z'
  congr

section Surjective

variable (Z : Published2.LinkedFieldTheory k fun M => V M.toOther)

/-- The maps of an official theory give maps for the linked bordisms of the proofs. -/
theorem exists_map :
    ∃ m : ∀ S T : Canon.ExtendedSurface, Canon.LinkedBordism S T → (V S →ₗ[k] V T),
      ∀ (M N : BordismB.ExtendedSurface) (X : Canon.LinkedBordism M.toOther N.toOther)
        (W : Published2.LinkedBordism M N), X.IsEquivalent (toProofs W) →
          m M.toOther N.toOther X = Z.map W := by
  choose f hf using fun M N => exists_isEquivalent_toProofs (M := M) (N := N)
  refine ⟨ExtendedSurface.equiv.piCongrLeft
    (fun S => ∀ T, Canon.LinkedBordism S T → (V S →ₗ[k] V T)) fun M =>
      ExtendedSurface.equiv.piCongrLeft
        (fun T => Canon.LinkedBordism M.toOther T → (V M.toOther →ₗ[k] V T))
          fun N X => Z.map (f M N X), fun M N X W h => ?_⟩
  refine (congrFun (congrFun (Equiv.piCongrLeft_apply_apply _ ExtendedSurface.equiv _ M) _) X).trans
    ((congrFun (Equiv.piCongrLeft_apply_apply _ ExtendedSurface.equiv _ N) X).trans ?_)
  exact Z.map_congr (isEquivalent_toProofs_iff.1 ((hf M N X).symm.trans h))

/-- The isomorphisms of an official theory for disjoint unions give isomorphisms for the surfaces of
the proofs. -/
theorem exists_tensor :
    ∃ t : ∀ S S' : Canon.ExtendedSurface, V S ⊗[k] V S' ≃ₗ[k] V (S.disjointUnion S'),
      tensorAt t = Z.tensor := by
  refine ⟨ExtendedSurface.equiv.piCongrLeft
    (fun S => ∀ S', V S ⊗[k] V S' ≃ₗ[k] V (S.disjointUnion S')) fun M =>
      ExtendedSurface.equiv.piCongrLeft
        (fun S' => V M.toOther ⊗[k] V S' ≃ₗ[k] V (M.toOther.disjointUnion S'))
          fun N => (Z.tensor M N).trans (castEquiv k V (toOther_sum M N)), ?_⟩
  funext M N
  refine (congrArg (LinearEquiv.trans · _)
    ((congrFun (Equiv.piCongrLeft_apply_apply _ ExtendedSurface.equiv _ M) N.toOther).trans
      (Equiv.piCongrLeft_apply_apply _ ExtendedSurface.equiv _ N))).trans ?_
  exact LinearEquiv.ext fun z => castEquiv_castEquiv (k := k) (toOther_sum M N)
    (toOther_sum M N).symm (Z.tensor M N z)

/-- Every official theory comes from a theory of the proofs. -/
theorem exists_official_eq : ∃ F : Canon.LinkedFieldTheory k V, official F = Z := by
  obtain ⟨m, hm⟩ := exists_map Z
  obtain ⟨t, ht⟩ := exists_tensor Z
  have hcongr : ∀ {S T : Canon.ExtendedSurface} {X Y : Canon.LinkedBordism S T},
      X.IsEquivalent Y → m S T X = m S T Y := by
    intro S T X Y h
    obtain ⟨M, rfl⟩ := surjective_toOther S
    obtain ⟨N, rfl⟩ := surjective_toOther T
    obtain ⟨W, hW⟩ := exists_isEquivalent_toProofs Y
    rw [hm M N X W (h.trans hW), hm M N Y W hW]
  have hcomp : ∀ {S T U : Canon.ExtendedSurface} (X : Canon.LinkedBordism S T)
      (Y : Canon.LinkedBordism T U), m S U (X.comp Y) = (m T U Y).comp (m S T X) := by
    intro S T U X Y
    obtain ⟨M, rfl⟩ := surjective_toOther S
    obtain ⟨N, rfl⟩ := surjective_toOther T
    obtain ⟨P, rfl⟩ := surjective_toOther U
    obtain ⟨W₁, h₁⟩ := exists_isEquivalent_toProofs X
    obtain ⟨W₂, h₂⟩ := exists_isEquivalent_toProofs Y
    rw [hm M N X W₁ h₁, hm N P Y W₂ h₂, hm M P _ (W₁.comp W₂)
      ((h₁.comp h₂).trans (toProofs_comp W₁ W₂)), Z.map_comp]
  have hW : ∀ {M N : BordismB.ExtendedSurface} (W : Published2.LinkedBordism M N),
      m M.toOther N.toOther (toProofs W) = Z.map W := fun W => hm _ _ _ W (.refl _)
  have hcast : ∀ {M N : BordismB.ExtendedSurface} (z : V M.toOther ⊗[k] V N.toOther),
      castEquiv k V (toOther_sum M N).symm (t M.toOther N.toOther z) = Z.tensor M N z :=
    fun {M N} z => congrArg (fun f => f M N z) ht
  refine ⟨{
    finite := fun S => by
      obtain ⟨M, rfl⟩ := surjective_toOther S
      exact Z.finite M
    map := fun {S T} => m S T
    map_congr := hcongr
    map_comp := hcomp
    map_id := fun S => by
      obtain ⟨M, rfl⟩ := surjective_toOther S
      exact (hm M M _ _ (toProofs_mappingCylinder _ _)).trans (Z.map_cylinder M)
    tensor := t
    unit := (castEquiv k V toOther_empty.symm).trans Z.unit
    map_sum := fun {S T S' T'} X X' => by
      obtain ⟨M, rfl⟩ := surjective_toOther S
      obtain ⟨N, rfl⟩ := surjective_toOther T
      obtain ⟨M', rfl⟩ := surjective_toOther S'
      obtain ⟨N', rfl⟩ := surjective_toOther T'
      obtain ⟨W, h⟩ := exists_isEquivalent_toProofs X
      obtain ⟨W', h'⟩ := exists_isEquivalent_toProofs X'
      refine TensorProduct.ext' fun x y =>
        (castEquiv k V (toOther_sum N N').symm).injective ?_
      have e := map_sum_tensorAt (fun {S T} => m S T) hcongr t W W' (x ⊗ₜ y)
      rw [hW, ht, Z.map_sum, ← hcongr (h.sum h')] at e
      refine e.symm.trans ?_
      rw [← hm M N X W h, ← hm M' N' X' W' h']
      exact (hcast _).symm
    map_sumComm := fun S S' v w => by
      obtain ⟨M, rfl⟩ := surjective_toOther S
      obtain ⟨N, rfl⟩ := surjective_toOther S'
      have e := map_sumComm_tensorAt (fun {S T} => m S T) hcongr t (v ⊗ₜ w)
      rw [hW, ht, Z.map_braiding, ← hcast] at e
      exact (castEquiv k V (toOther_sum N M).symm).injective e.symm
    map_sumAssoc := fun S S' S'' u v w => by
      obtain ⟨M, rfl⟩ := surjective_toOther S
      obtain ⟨N, rfl⟩ := surjective_toOther S'
      obtain ⟨P, rfl⟩ := surjective_toOther S''
      have e := map_sumAssoc_tensorAt (fun {S T} => m S T) hcongr t (u ⊗ₜ v) w
      rw [hW, ht, Z.map_associator, ← ht, tensorAt_tensorAt'] at e
      exact (castEquiv k V (toOther_sum_sum' M N P).symm).injective e.symm
    map_sumEmpty := fun S v w => by
      obtain ⟨M, rfl⟩ := surjective_toOther S
      have e := map_sumEmpty_tensorAt (fun {S T} => m S T) hcongr t v w
      rw [hW, ht, Z.map_rightUnitor] at e
      exact e.symm }, ext (fun W => hW W) ht (LinearEquiv.ext fun z =>
        congrArg Z.unit (castEquiv_castEquiv toOther_empty toOther_empty.symm z))⟩

end Surjective

/-! ### The bijection -/

/-- **Field theories on linked bordisms.** For every commutative ring and all state modules, the
theories of the proofs are the official theories.  The official surface `M` has the state module of
the same surface `M.toOther` of the proofs. -/
def theoryEquiv :
    Canon.LinkedFieldTheory k V ≃ Published2.LinkedFieldTheory k fun M => V M.toOther :=
  Equiv.ofBijective official ⟨injective_official, exists_official_eq⟩

variable (F : Canon.LinkedFieldTheory k V) {M N : BordismB.ExtendedSurface}

/-- Corresponding theories have the same map for every linked bordism. -/
theorem theoryEquiv_map (W : Published2.LinkedBordism M N) :
    (theoryEquiv F).map W = F.map (toProofs W) :=
  rfl

/-- Corresponding theories have the same isomorphisms for disjoint unions. -/
theorem theoryEquiv_tensor (z : V M.toOther ⊗[k] V N.toOther) :
    (theoryEquiv F).tensor M N z =
      LinearEquiv.cast (R := k) (M := V) (toOther_sum M N).symm (F.tensor _ _ z) :=
  rfl

/-- Corresponding theories have the same isomorphism for the empty surface. -/
theorem theoryEquiv_unit (v : V (BordismB.ExtendedSurface.toOther .empty)) :
    (theoryEquiv F).unit v = F.unit (LinearEquiv.cast (R := k) (M := V) toOther_empty v) :=
  rfl

end Published2.Links.LinkedFieldTheory

end
