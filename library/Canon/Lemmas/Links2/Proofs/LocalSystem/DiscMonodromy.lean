import Canon.FockGoncharov.HigherTeichmuller.FramedLocalSystem
import Canon.Other.Proofs.Lemmas.AlgebraicGroup.TrivialRepresentations
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RepLocalSystem.SystemMonodromy

/-!
# The monodromy of a framed local system and of its system of discs

Let `G` be a group functor whose points over the field are mapped to by `PGL_m`. A framed local
system gives on every representation of `G` a local system of modules, and the values of these on
unions of discs are a system of discs.

## Main statements

* `Published2.Links.DiscMonodromy.exists_monodromy_eq`: the monodromy of this system of discs is the
  monodromy of the framed local system, acting on the representations.
-/

open CategoryTheory TensorProduct Canon Canon.AlgebraicRep
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.DiscMonodromy

universe u

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- A point of a group functor over the base ring acts on the module of a representation. -/
def pointAction (V : AlgebraicRep G) : G.obj (CommAlgCat.of k k) →* (V.module ≃ₗ[k] V.module) where
  toFun g := ((TensorProduct.lid k V.module).symm.trans (V.action (CommAlgCat.of k k) g)).trans
    (TensorProduct.lid k V.module)
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp

theorem hom_pointAction {V W : AlgebraicRep G} (f : V ⟶ W) (g : G.obj (CommAlgCat.of k k))
    (v : V.module) : f.hom (pointAction V g v) = pointAction W g (f.hom v) := by
  have h := f.comm (CommAlgCat.of k k) g (1 ⊗ₜ v)
  have key : ∀ x : k ⊗[k] V.module, f.hom (TensorProduct.lid k V.module x) =
      TensorProduct.lid k W.module (f.hom.lTensor k x) := fun x => by
    induction x with
    | zero => simp
    | tmul a v => simp
    | add x y hx hy => simp [hx, hy]
  exact (key _).trans (congrArg _ h)

/-- A homomorphism from a group to the points of a group functor as a monodromy datum on the modules
of representations. -/
def datum {Γ : Type u} [Group Γ] (ρ : Γ →* G.obj (CommAlgCat.of k k)) :
    RepMonodromy Γ (forgetAction G) where
  hom I _ :=
    { toFun γ := NatIso.ofComponents
        (fun W : AlgebraicRep (groupFunctorPi k G I) =>
          (pointAction W fun i => ρ (γ i)).toModuleIso) fun f => by
            ext v
            exact (hom_pointAction f _ v).symm
      map_one' := by
        ext W v
        have h : (fun i => ρ ((1 : I → Γ) i)) = 1 := funext fun _ => map_one ρ
        exact LinearEquiv.congr_fun ((congrArg (pointAction W) h).trans (map_one _)) v
      map_mul' γ δ := by
        ext W v
        have h : (fun i => ρ ((γ * δ) i)) = (fun i => ρ (γ i)) * fun i => ρ (δ i) :=
          funext fun _ => map_mul ρ _ _
        exact LinearEquiv.congr_fun ((congrArg (pointAction W) h).trans (map_mul _ _ _)) v }
  hom_comp f δ W := by
    ext v
    rfl

variable {K : Type u} [Field K] {m n : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}
  [PathConnectedSpace ↥((P : Set M)ᶜ)] [IsHausdorffLocallyEuclidean n ↥((P : Set M)ᶜ)]

/-- **The monodromy of a system of discs is that of a local system.** Let `L` be a framed local
system for `PGL_m` on a connected manifold with punctures, and let `PGL_m(K)` map to the `K`-points
of a group functor `G`. Then there is a system of discs, with the modules of the representations of
`G` as values at a base point, on which finitely many loops act by the monodromy of `L` along each
of them. -/
theorem exists_monodromy_eq (L : FockGoncharov.FramedLocalSystem K m P) (x₀ : ↥((P : Set M)ᶜ))
    {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} (φ : PGL(m, K) →* G.obj (CommAlgCat.of K K)) :
    ∃ (T : DiscSystem G n ↥((P : Set M)ᶜ) (ModuleCat.{u} K))
      (e : T.baseFunctor x₀ ≅ forgetAction G),
      ∀ (I : Type u) [Finite I] (γ : I → FundamentalGroup ↥((P : Set M)ᶜ) x₀)
        (W : AlgebraicRep (groupFunctorPi K G I)),
        (e.inv.app _ ≫ ((T.monodromy x₀).hom I γ).hom.app W ≫ e.hom.app _).hom =
          (pointAction W fun i => φ (L.monodromy x₀ (γ i))).toLinearMap := by
  classical
  let θ := datum (φ.comp (L.monodromy x₀))
  let sp : ∀ y, FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y := fun y =>
    if h : x₀ = y then eqToHom (congrArg _ h)
    else FundamentalGroupoid.fromPath ⟦PathConnectedSpace.somePath x₀ y⟧
  have hsp : sp x₀ = 𝟙 _ := dif_pos rfl
  refine ⟨θ.systemAlong sp, θ.baseFunctorIso sp (n := n), fun I _ γ W => ?_⟩
  have h := θ.intertwines_baseFunctorIso sp (n := n) hsp I γ W
  rw [h, Iso.inv_hom_id_app_assoc]
  rfl

end Published2.Links.DiscMonodromy
