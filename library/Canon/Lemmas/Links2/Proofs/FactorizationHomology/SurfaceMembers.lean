/-
The discs among the surfaces, and the members of families of surfaces, in the proofs and officially.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Existence.MemberSlices
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Published2.FactorizationHomology.DiskSurfaces

/-!
# Discs and members in the ∞-category of surfaces

The proof of excision for surfaces takes the member of index `i` of a family of surfaces by a map of
simplicial sets.  Officially such a functor is associated to the inert map `ρ^i : ⟨n⟩ → ⟨1⟩` of
pointed finite sets, which determines it up to natural equivalence.  The same proof uses the discs
in the ∞-category of surfaces.

## Main results

* `Published2.Links.SurfaceMembers.isAssociatedFunctor_rho_iff`: the functors associated to `ρ^i`
  are those naturally equivalent to the map of the proof.
* `Published2.Links.SurfaceMembers.disksPart_eq_diskSurfaces`: the discs.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  FactorizationHomology

namespace Published2.Links.SurfaceMembers

section Transport

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A functor that is naturally equivalent to one associated to an edge is associated to this edge
too, for every coCartesian fibration over an ∞-category. -/
theorem isAssociatedFunctor_of_areNaturallyEquivalent [Quasicategory S]
    (hp : IsCoCartesianFibration p) {a b : S _⦋0⦌} {f : Edge a b}
    {F G : (fibre p a : SSet.{u}) ⟶ fibre p b} (hF : IsAssociatedFunctor p f F)
    (e : AreNaturallyEquivalent F G) : IsAssociatedFunctor p f G := by
  have := hp.1
  obtain ⟨kF, ⟨kFp, kFc⟩, kF₀, kF₁⟩ := hF
  obtain ⟨k, k₀, k₁, kp, kc⟩ :=
    (AreNaturallyEquivalent.comp_fibre_ι (q := p) e).exists_invertibleTransformation
  let K : SSet.{u} := fibre p a
  have hface : ∀ i, K ◁ SSet.stdSimplex.δ i ≫ snd K Δ[2] ≫
      SSet.yonedaEquiv.symm (S.σ 1 f.edge) =
      snd K Δ[1] ≫ SSet.yonedaEquiv.symm (S.δ i (S.σ 1 f.edge)) := fun i => by
    rw [whiskerLeft_snd_assoc]
    refine congrArg (_ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h₂ : S.δ 2 (S.σ 1 f.edge) = f.edge := S.δ_comp_σ_succ_apply 1 f.edge
  have h₁ : S.δ 1 (S.σ 1 f.edge) = f.edge := S.δ_comp_σ_self_apply 1 f.edge
  have h₀ : S.δ 0 (S.σ 1 f.edge) = S.σ 0 b :=
    (S.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by simp) f.edge).trans (congrArg (S.σ 0) f.tgt_eq)
  have hb : SSet.yonedaEquiv.symm (S.σ 0 b) = SSet.const b := (Equiv.symm_apply_eq _).2
    (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => S.map φ.op b) (Subsingleton.elim _ _))
  obtain ⟨σ, σ₂, σ₀, σp⟩ := exists_prism_over (q := p) kF k (kF₁.trans k₀.symm)
    (snd K Δ[2] ≫ SSet.yonedaEquiv.symm (S.σ 1 f.edge))
    ((hface 2).trans ((congrArg (fun e => snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) h₂).trans
      kFp.symm))
    ((hface 0).trans ((congrArg (fun e => snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) h₀).trans
      (by rw [kp, Category.assoc, fibre_ι_comp, hb, comp_const, comp_const, comp_const])))
  refine ⟨K ◁ SSet.stdSimplex.δ 1 ≫ σ, ⟨?_, fun x => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, σp]
    exact (hface 1).trans (congrArg (fun e => snd K Δ[1] ≫ SSet.yonedaEquiv.symm e) h₁)
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3, X.δ i t =
        SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ SSet.stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ x i), SSet.stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hp.1 t
      (by rw [face, σ₂]; exact kFc x)
      (by rw [face, σ₀]; exact isCoCartesianEdge_component_of_isInvertibleTransformation hp kc x)
    rwa [face] at hlong
  · refine Eq.trans ?_ kF₀
    rw [← σ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [K]) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl
  · refine Eq.trans ?_ k₁
    rw [← σ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [K]) ?_)
    ext d y
    exact SSet.stdSimplex.ext _ _ fun l => rfl

end Transport

variable (s : Bool)

/-- In the families of surfaces the map of the proof that takes the member of index `i` is a functor
associated to the inert map `ρ^i`. -/
theorem isAssociatedFunctor_memberMap {n : ℕ} (i : Fin n) :
    IsAssociatedFunctor (Mfld2Op.{u} s).2 (NFin.rho n i) (Mfld2Op.memberMap s i) :=
  ⟨OperadicNerve.memberTransformation (Surface.forget s) _ n i,
    ⟨OperadicNerve.memberTransformation_comp_proj _ _ n i,
      OperadicNerve.isCoCartesianEdge_memberTransformation_component _ _ n i⟩,
    OperadicNerve.ι₀_comp_memberTransformation _ _ n i, rfl⟩

/-- **Taking a member of a family of surfaces.**  A functor from the families with `n` members to
the surfaces is associated to the inert map `ρ^i` exactly when it is naturally equivalent to the map
of the proof that takes the member of index `i`. -/
theorem isAssociatedFunctor_rho_iff {n : ℕ} (i : Fin n)
    (F : (fibre (Mfld2Op.{u} s).2 (NFin.pt n) : SSet.{u + 1}) ⟶
      fibre (Mfld2Op.{u} s).2 (NFin.pt 1)) :
    IsAssociatedFunctor (Mfld2Op.{u} s).2 (NFin.rho n i) F ↔
      AreNaturallyEquivalent (Mfld2Op.memberMap s i) F :=
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have hp := Mfld2Op.isCoCartesianFibration.{u} s
  ⟨(isAssociatedFunctor_memberMap s i).areNaturallyEquivalent hp rfl,
    isAssociatedFunctor_of_areNaturallyEquivalent hp (isAssociatedFunctor_memberMap s i)⟩

/-- **The discs among the surfaces.**  The discs of the proof are the official full subcategory of
discs without boundary, for framed and for oriented surfaces. -/
theorem disksPart_eq_diskSurfaces :
    Mfld2Op.disksPart.{u} s = Published2.FactorizationHomology.diskSurfaces s false :=
  rfl

end Published2.Links.SurfaceMembers
