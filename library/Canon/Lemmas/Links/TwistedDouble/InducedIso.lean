/-
Isomorphisms of induced modules over the twisted quantum double.
-/
import Canon.Lemmas.Links.TwistedDouble.SimpleModules

/-!
# Isomorphisms of induced modules

Two modules over `D^ω G` that are induced from nonzero projective representations of the centralizers
of `g` and `g'` can only be isomorphic if `g` and `g'` are conjugate
(`Published.TwistedDouble.isConj_of_iso`), and for `g = g'` they are isomorphic if and only if the two
projective representations are (`Published.TwistedDouble.nonempty_inducedModule_iso_iff`).
-/

universe u v

open CategoryTheory groupCohomology RepresentationTheory TwistedQuantumDouble

noncomputable section

namespace Published.TwistedDouble

section Stabilizer

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : G × G × G → kˣ} {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)}

/-- A morphism of modules over `D^ω G` restricts to the components of degree `g`. -/
def stabilizerHom {X Y : RepObj ω hω} (f : X ⟶ Y) (g : G) :
    stabilizerRep X g ⟶ stabilizerRep Y g where
  val := f.1.restrict fun _ hv => mem_component.2 (RepObj.proj_map f (mem_component.1 hv))
  property c := LinearMap.ext fun v => Subtype.ext (RepObj.map_op f g c (v : component X g).1)

/-- Isomorphic modules over `D^ω G` have isomorphic components. -/
def stabilizerIso {X Y : RepObj ω hω} (f : X ≅ Y) (g : G) :
    stabilizerRep X g ≅ stabilizerRep Y g where
  hom := stabilizerHom f.hom g
  inv := stabilizerHom f.inv g
  hom_inv_id := Subtype.ext (LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun (congrArg Subtype.val f.hom_inv_id) (v : component X g).1))
  inv_hom_id := Subtype.ext (LinearMap.ext fun v => Subtype.ext
    (LinearMap.congr_fun (congrArg Subtype.val f.inv_hom_id) (v : component Y g).1))

end Stabilizer

variable {k G : Type u} [Field k] [Group G] [Fintype G] [DecidableEq G] {ω : G × G × G → kˣ}
  {hω : IsNormalizedMulCocycle₃ fun a b c => ω (a, b, c)} {g : G}
  {V W : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g}) (stabilizerCocycle ω g)}

variable (hω) in
/-- The morphism of induced modules that composes functions with a morphism of projective
representations. -/
def inducedHom (f : V ⟶ W) : inducedModule g V hω ⟶ inducedModule g W hω where
  val :=
    { toFun := fun F => ⟨fun x => TwistedFDRep.toLinearMap f (F.1 x), fun c x =>
        (LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ f c) (F.1 x)).symm.trans
          ((congrArg (TwistedFDRep.toLinearMap f) (ρ_apply F c x)).trans
            (map_smul (TwistedFDRep.toLinearMap f) _ _))⟩
      map_add' := fun F F' => Subtype.ext (funext fun x => map_add (TwistedFDRep.toLinearMap f) _ _)
      map_smul' := fun a F => Subtype.ext (funext fun x => map_smul (TwistedFDRep.toLinearMap f) _ _) }
  property := RepObj.mem_intertwiners fun h y F => Subtype.ext (funext fun x => by
    change TwistedFDRep.toLinearMap f (((inducedModule g V hω).op h y F).1 x) = _
    rw [op_inducedModule_apply, op_inducedModule_apply]
    split_ifs
    · exact map_smul _ _ _
    · exact map_zero _)

variable (hω) in
/-- Isomorphic projective representations induce isomorphic modules. -/
def inducedIso (f : V ≅ W) : inducedModule g V hω ≅ inducedModule g W hω where
  hom := inducedHom hω f.hom
  inv := inducedHom hω f.inv
  hom_inv_id := Subtype.ext (LinearMap.ext fun F => Subtype.ext (funext fun x =>
    LinearMap.congr_fun (congrArg TwistedFDRep.toLinearMap f.hom_inv_id) (F.1 x)))
  inv_hom_id := Subtype.ext (LinearMap.ext fun F => Subtype.ext (funext fun x =>
    LinearMap.congr_fun (congrArg TwistedFDRep.toLinearMap f.inv_hom_id) (F.1 x)))

/-- Two induced modules are isomorphic if and only if the two projective representations of the
centralizer are. -/
theorem nonempty_inducedModule_iso_iff :
    Nonempty (inducedModule g V hω ≅ inducedModule g W hω) ↔ Nonempty (V ≅ W) :=
  ⟨fun ⟨f⟩ => ⟨(stabilizerRepInducedIso hω g V).symm ≪≫ stabilizerIso f g ≪≫
    stabilizerRepInducedIso hω g W⟩, fun ⟨f⟩ => ⟨inducedIso hω f⟩⟩

/-- Modules induced from nonzero projective representations of the centralizers of `g` and `g'` can
only be isomorphic if `g` and `g'` are conjugate. -/
theorem isConj_of_iso {g' : G} [Nontrivial V.V]
    {V' : TwistedFDRep.Obj.{u, u, u} k (Subgroup.centralizer {g'}) (stabilizerCocycle ω g')}
    (f : inducedModule g V hω ≅ inducedModule g' V' hω) : IsConj g' g := by
  refine isConj_of_component_ne_bot (V := V') (hω := hω) ?_
  have : Nontrivial (component (inducedModule g V hω) g) := (valueOne hω g V).toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : component (inducedModule g V hω) g)
  refine (Submodule.ne_bot_iff _).2 ⟨f.hom.1 v.1,
    mem_component.2 (RepObj.proj_map f.hom (mem_component.1 v.2)), fun h => hv (Subtype.ext ?_)⟩
  rw [← show f.inv.1 (f.hom.1 v.1) = v.1 from
    LinearMap.congr_fun (congrArg Subtype.val f.hom_inv_id) v.1, h, map_zero]
  rfl

end Published.TwistedDouble
