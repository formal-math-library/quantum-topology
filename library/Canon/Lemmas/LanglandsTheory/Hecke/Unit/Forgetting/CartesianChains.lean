import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.ChainBackLift
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Forgetting.RootedBackLift
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs

/-!
# Chains of all outputs have cartesian lifts along node bijective maps

A chain over the part of a node bijective map of operations with the module as output is one on
the curve, and it has a cartesian lift to the whole over the same algebra: nothing maps to a
chain on the curve from the chains over other outputs.

## Main results

* `LanglandsTheory.exists_isStronglyCartesian_of_keepsNodes`: the lifts along arrows that keep the
  nodes.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat LanglandsStatement

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- A lift of an arrow between the images of its ends has it as its image. -/
theorem eq_map_of_isHomLift {E B : Type*} [Category E] [Category B] (P : E ⥤ B) {a b : E}
    {φ : a ⟶ b} {f : P.obj a ⟶ P.obj b} (h : P.IsHomLift f φ) : f = P.map φ :=
  have := h
  IsHomLift.eq_of_isHomLift P f φ

variable {χ hχ} in
/-- A map of chains on the curve through which the maps into its target factor uniquely is
cartesian among the chains of all outputs. -/
theorem isStronglyCartesian_inclLeft {A' A : RootedGlobalChain.{u, u + 1} L} (m : A' ⟶ A)
    (hfac : ∀ {B : RootedGlobalChain.{u, u + 1} L} (g : B ⟶ A)
      (v : B.chain.operation ⟶ A'.chain.operation) (ψ : B.chain.algebra ⟶ A'.chain.algebra),
      v ≫ m.chain.operation = g.chain.operation → ψ ≫ m.chain.map = g.chain.map →
        ∃! h : B ⟶ A', h.chain.operation = v ∧ h.chain.map = ψ ∧ h ≫ m = g) :
    (HeckeChain.toBase χ hχ).IsStronglyCartesian
      ((RootedGlobalChain.toBase L).map m)
      ((Collage.inclLeft (P := partMaps χ hχ)).map m) where
  toIsHomLift := IsHomLift.map (HeckeChain.toBase χ hχ) _
  universal_property' := by
    rintro (B | b) w g hg
    · have e : w ≫ (RootedGlobalChain.toBase L).map m = (RootedGlobalChain.toBase L).map g :=
        eq_map_of_isHomLift (HeckeChain.toBase χ hχ) hg
      obtain ⟨h, ⟨h₁, h₂, h₃⟩, huniq⟩ := hfac g w.1 w.2 (congrArg Prod.fst e)
        (congrArg Prod.snd e)
      refine ⟨h, ⟨?_, h₃⟩, ?_⟩
      · rw [show w = (RootedGlobalChain.toBase L).map h from (Prod.ext h₁ h₂).symm]
        exact IsHomLift.map (HeckeChain.toBase χ hχ)
          (a := Collage.left B) (b := Collage.left A') h
      · rintro h' ⟨hl, hc⟩
        have e' : w = (RootedGlobalChain.toBase L).map h' :=
          eq_map_of_isHomLift (HeckeChain.toBase χ hχ) hl
        exact huniq h' ⟨(congrArg Prod.fst e').symm, (congrArg Prod.snd e').symm, hc⟩
    · exact PEmpty.elim g

/-- Lifts over equal arrows are cartesian together. -/
theorem isStronglyCartesian_of_mk_eq {E B : Type*} [Category E] [Category B] (P : E ⥤ B)
    {R S R' S' : B} {f : R ⟶ S} {f' : R' ⟶ S'} (h : Arrow.mk f = Arrow.mk f') {a b : E}
    {m : a ⟶ b} (hm : P.IsStronglyCartesian f m) : P.IsStronglyCartesian f' m := by
  obtain ⟨rfl, rfl, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  exact e ▸ hm

/-- A chain over an operation with the module as output is one on the curve. -/
theorem exists_left_of_module (y : HeckeChain χ hχ) (σ : ModuleOperation.{u + 1})
    (h : ((HeckeChain.toBase χ hχ).obj y).1 = σ.toOperationObj) :
    ∃ A : RootedGlobalChain.{u, u + 1} L, y = Collage.left A ∧ A.chain.operation = σ := by
  obtain A | B | s := y
  · refine ⟨A, rfl, ?_⟩
    have key : ∀ ρ : ModuleOperation.{u + 1}, ρ.toOperationObj = σ.toOperationObj → ρ = σ := by
      rintro ⟨a, b, f⟩ e
      obtain ⟨a', b', f'⟩ := σ
      injection e with e₁ e₂ e₃
      subst e₁ e₂
      exact congrArg _ (eq_of_heq e₃)
    exact key _ h
  · exact ((LanglandsSpectral.isEmpty_colour_to_module B.operation σ).false (eqToHom h)).elim
  · exact ((LanglandsSpectral.isEmpty_scalar_to_module s.1 σ).false (eqToHom h)).elim

/-- A chain on the curve has a cartesian lift along a node bijective map. -/
theorem exists_isStronglyCartesian_left (A : RootedGlobalChain.{u, u + 1} L)
    {ρ : ModuleOperation.{u + 1}} {o : ρ ⟶ A.chain.operation} (ho : IsNodeBijective o) :
    ∃ (x : HeckeChain χ hχ) (m : x ⟶ Collage.left A),
      (HeckeChain.toBase χ hχ).IsStronglyCartesian
        ((ModuleOperation.toOperation.map o, 𝟙 A.chain.algebra) :
          ((ρ.toOperationObj, A.chain.algebra) : HeckeOperationWithAlgebra k) ⟶
            (A.chain.operation.toOperationObj, A.chain.algebra)) m := by
  let f := ChainBack.fromChain A.chain ho
  have hf : IsNodeBijective f.operation := ho
  have hmap : IsIso f.map := show IsIso (𝟙 A.chain.algebra) from inferInstance
  obtain ⟨m, hm, hfac⟩ := RootedBack.exists_cartesian A f hf hmap fun g v ψ hv hψ => by
    obtain ⟨h, ⟨h₁, h₂, h₃⟩, huniq⟩ := ChainBack.existsUnique_factor A.chain ho g v hv
    have e : ψ = g.map := (Category.comp_id ψ).symm.trans hψ
    exact ⟨h, ⟨h₁, h₂.trans e.symm, h₃⟩,
      fun h' hh => huniq h' ⟨hh.1, hh.2.1.trans e, hh.2.2⟩⟩
  refine ⟨_, (Collage.inclLeft (P := partMaps χ hχ)).map m,
    isStronglyCartesian_of_mk_eq _ ?_ (isStronglyCartesian_inclLeft m fun g v ψ hv hψ => ?_)⟩
  · refine congrArg Arrow.mk (?_ : (RootedGlobalChain.toBase L).map m = _)
    exact Prod.ext (congrArg GlobalChain.Hom.operation hm) (congrArg GlobalChain.Hom.map hm)
  · exact hfac g v ψ ((congrArg (v ≫ ·) (congrArg GlobalChain.Hom.operation hm)).symm.trans hv)
      ((congrArg (ψ ≫ ·) (congrArg GlobalChain.Hom.map hm)).symm.trans hψ)

/-- **Chains of all outputs have cartesian lifts along arrows that keep the nodes**, over a
constant algebra. -/
theorem exists_isStronglyCartesian_of_keepsNodes (y : HeckeChain χ hχ)
    (a : Arrow HeckeOperation.{u}) (ha : KeepsNodes a)
    (hy : ((HeckeChain.toBase χ hχ).obj y).1 = a.right) :
    ∃ (x : HeckeChain χ hχ) (m : x ⟶ y), (HeckeChain.toBase χ hχ).IsStronglyCartesian
      ((a.hom, 𝟙 ((HeckeChain.toBase χ hχ).obj y).2) :
        ((a.left, ((HeckeChain.toBase χ hχ).obj y).2) : HeckeOperationWithAlgebra k) ⟶
          (a.right, ((HeckeChain.toBase χ hχ).obj y).2)) m := by
  obtain ⟨σ, rfl⟩ | ⟨σ, σ', o, ho, rfl⟩ := ha
  · have : (HeckeChain.toBase χ hχ).IsHomLift ((𝟙 σ, 𝟙 _) :
        ((σ, ((HeckeChain.toBase χ hχ).obj y).2) : HeckeOperationWithAlgebra k) ⟶ (σ, _)) (𝟙 y) :=
      IsHomLift.id (Prod.ext hy rfl)
    exact ⟨y, 𝟙 y, @Functor.IsStronglyCartesian.of_isIso _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _
      _ (𝟙 y) this _⟩
  · obtain ⟨A, rfl, rfl⟩ := exists_left_of_module χ hχ y σ' hy
    exact exists_isStronglyCartesian_left χ hχ A ho

end LanglandsTheory

end
