import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeDomains
import Canon.LanglandsStatement.GlobalCut

/-!
# Morphisms of chains on the curve from their maps at the cuts

Every node restricts to the one where nothing has acted and every label is punctured, and the
maps of bundles are determined there.  So a morphism is determined by its map at this node, and
exists as soon as there is a map at every cut compatible with it.

## Main results

* `LanglandsSpectral.globalHom_ext`
* `LanglandsSpectral.exists_torsor_of_cuts`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

section Nodes

variable {ρ : ModuleOperation.{w}}

/-- The node where nothing has acted and every label is punctured. -/
def wholeNode (ρ : ModuleOperation.{w}) : GlobalNode ρ where
  inputs := ∅
  punctured := Set.univ
  inputs_subset := Set.empty_subset _
  mem_of_before _ _ _ h := h.elim

/-- Every node restricts to it. -/
theorem le_wholeNode (n : GlobalNode ρ) : n ≤ wholeNode ρ :=
  ⟨Set.subset_univ _, fun _ _ j _ => Set.mem_univ j⟩

/-- The cut with the inputs of a node. -/
def cutUnder (n : GlobalNode ρ) : GlobalNode ρ where
  inputs := n.inputs
  punctured := ∅
  inputs_subset := n.inputs_subset
  mem_of_before := n.mem_of_before

/-- It restricts to the node. -/
theorem cutUnder_le (n : GlobalNode ρ) : cutUnder n ≤ n :=
  ⟨Set.empty_subset _, fun _ h => absurd Iff.rfl h⟩

end Nodes

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : GlobalChain.{u, w} X (hopfGroup k H)}

omit [IsAlgClosed k] in
/-- Restriction commutes with the maps of parts of the curve to the lifts. -/
theorem restrictDomain_liftDomain (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    {n n' : GlobalNode B.operation} (h : n ≤ n') :
    GlobalNode.restrictDomain B.points h ≫ GlobalChain.liftDomain o φ hp n =
      GlobalChain.liftDomain o φ hp n' ≫
        GlobalNode.restrictDomain A.points (GlobalNode.lift_monotone o h) := by
  refine graphsComplement.hom_ext ?_
  simp only [GlobalNode.restrictDomain, GlobalChain.liftDomain, Category.assoc,
    GlobalNode.domainHom_ι, reassoc_of% GlobalNode.domainHom_ι]
  simp [testHom]

/-- Morphisms with one operation and one map of algebras that agree at the node where every label
is punctured are equal. -/
theorem globalHom_ext {f g : GlobalChain.Hom A B} (ho : f.operation = g.operation)
    (hm : f.map = g.map)
    (ht : (f.torsor (wholeNode B.operation)).hom ≫
      (A.restrict (n := (wholeNode B.operation).lift g.operation)
        (n' := (wholeNode B.operation).lift f.operation) (by rw [ho])).hom =
      (g.torsor (wholeNode B.operation)).hom) : f = g := by
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm
  subst ho hm
  have h0 : (t (wholeNode B.operation)).hom = (t' (wholeNode B.operation)).hom :=
    (GlobalChain.comp_restrict_self _ _).symm.trans ht
  refine GlobalChain.Hom.ext' rfl rfl fun n => (GlobalChain.comp_restrict_self _ _).trans
    (congrArg MapOver.hom (mapOver_eq_of_restrictDomain B.points (le_wholeNode n)
      (B.restrict (le_wholeNode n)) ?_))
  rw [hn (le_wholeNode n), hn' (le_wholeNode n), h0]

/-- Maps of bundles at the cuts compatible with one at the node where every label is punctured
extend to all nodes. -/
theorem exists_torsor_of_cuts (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (top : MapOver (GlobalChain.liftDomain o φ hp (wholeNode B.operation))
      (B.torsor (wholeNode B.operation)) (A.torsor ((wholeNode B.operation).lift o)))
    (hc : ∀ c : GlobalNode B.operation, c.punctured = ∅ →
      ∃ m : MapOver (GlobalChain.liftDomain o φ hp c) (B.torsor c) (A.torsor (c.lift o)),
        (B.restrict (le_wholeNode c)).hom ≫ m.hom =
          top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode c))).hom) :
    ∃ f : GlobalChain.Hom A B, ∃ ho : f.operation = o, f.map = φ ∧
      (f.torsor (wholeNode B.operation)).hom ≫
        (A.restrict (n := (wholeNode B.operation).lift o)
          (n' := (wholeNode B.operation).lift f.operation) (by rw [ho])).hom = top.hom := by
  have key : ∀ n, ∃ t : MapOver (GlobalChain.liftDomain o φ hp n) (B.torsor n)
      (A.torsor (n.lift o)), (B.restrict (le_wholeNode n)).hom ≫ t.hom =
        top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode n))).hom := by
    intro n
    obtain ⟨m, hm⟩ := hc (cutUnder n) rfl
    let r := A.restrict (GlobalNode.lift_monotone o (cutUnder_le n))
    let t := r.lift ((B.restrict (cutUnder_le n)).compOver m
      (restrictDomain_liftDomain o φ hp (cutUnder_le n))) _ rfl
    refine ⟨t, r.isPullback.hom_ext ?_ ?_⟩
    · have h1 : t.hom ≫ r.hom = (B.restrict (cutUnder_le n)).hom ≫ m.hom :=
        MapOver.lift_hom_fst _ _ _ _
      rw [Category.assoc, h1, ← Category.assoc, B.restrict_trans, hm, Category.assoc,
        A.restrict_trans]
    · rw [Category.assoc, t.isPullback.w, Category.assoc,
        (A.restrict (GlobalNode.lift_monotone o (le_wholeNode n))).isPullback.w,
        ← Category.assoc, (B.restrict (le_wholeNode n)).isPullback.w, ← Category.assoc,
        top.isPullback.w, Category.assoc, Category.assoc, restrictDomain_liftDomain]
  choose t ht using key
  refine ⟨⟨o, φ, hp, t, fun {n n'} h => ?_⟩, rfl, rfl, ?_⟩
  · refine congrArg MapOver.hom (mapOver_eq_of_restrictDomain B.points (le_wholeNode n')
      (B.restrict (le_wholeNode n'))
      (m := (B.restrict h).compOver (t n) (restrictDomain_liftDomain o φ hp h))
      (m' := (t n').compOver (A.restrict (GlobalNode.lift_monotone o h)) rfl) ?_)
    show _ ≫ _ ≫ _ = _ ≫ _ ≫ _
    rw [← Category.assoc, B.restrict_trans, ht n, ← Category.assoc, ht n', Category.assoc,
      A.restrict_trans]
  · have h := ht (wholeNode B.operation)
    rw [show (B.restrict (le_wholeNode (wholeNode B.operation))).hom = 𝟙 _ from
        B.restrict_refl _, Category.id_comp] at h
    exact (GlobalChain.comp_restrict_self _ _).trans
      (h.trans (GlobalChain.comp_restrict_self _ _))

end LanglandsSpectral

end
