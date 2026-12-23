import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps
import Canon.LanglandsStatement.RootedCrossChain

/-!
# Maps of roots at the cuts of a map of chains

A morphism of chains with roots is one of chains with a family of maps of roots.  The map at the
cut after a run is determined by the one before it and by a map to a chain with roots on discs,
and maps compatible on two runs in succession are so on the later one.

## Main results

* `LanglandsSpectral.exists_rootStep`, `LanglandsSpectral.rootStep_unique`
* `LanglandsSpectral.homOfRootFamily`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {A B : RootedGlobalChain.{u, w} L}

/-- The map of rings of an isomorphism of algebras is bijective. -/
theorem bijective_toRingHom_of_isIso {R S : CommAlgCat.{u} k} (φ : R ⟶ S) [IsIso φ] :
    Function.Bijective φ.hom.toRingHom :=
  ConcreteCategory.bijective_of_isIso φ

/-- For every cut of a part a map of roots to it from its lift. -/
abbrev RootFamily (A B : RootedGlobalChain.{u, w} L) (h : GlobalChain.Hom A.chain B.chain) :
    Type u :=
  ∀ {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation},
    D = c.lift h.operation → A.rootModule D →ₛₗ[h.map.hom.toRingHom] B.rootModule c

/-- The maps at a cut span and respect the squares. -/
def IsRootMap (h : GlobalChain.Hom A.chain B.chain) (r : RootFamily A B h)
    (c : GlobalCut B.chain.operation) : Prop :=
  ∀ {D : GlobalCut A.chain.operation} (e : D = c.lift h.operation),
    Submodule.span B.chain.algebra (Set.range (r e)) = ⊤ ∧
      ∀ x y, RootedGlobalChain.lineMap h (congrArg Subtype.val e).le (A.square D x y) =
        B.square c (r e x) (r e y)

/-- A family of maps of roots commutes with the identifications of equal cuts. -/
theorem rootFamily_rootCast {h : GlobalChain.Hom A.chain B.chain} (r : RootFamily A B h)
    {D D' : GlobalCut A.chain.operation} {c c' : GlobalCut B.chain.operation} (a : D = D')
    (b : c = c') (e : D = c.lift h.operation) (e' : D' = c'.lift h.operation)
    (x : A.rootModule D) : B.rootCast b (r e x) = r e' (A.rootCast a x) := by
  subst a b
  rfl

/-- The map of chains with roots of a family of maps of roots. -/
def homOfRootFamily (h : GlobalChain.Hom A.chain B.chain) (r : RootFamily A B h)
    (hr : ∀ c, IsRootMap h r c) : A ⟶ B where
  chain := h
  root {_ c} e :=
    { point := GlobalChain.cutMap h (congrArg Subtype.val e).le
      root := (r e).toAddMonoidHom
      root_smul := (r e).map_smulₛₗ
      span_range_root := (hr c e).1
      map_square := (hr c e).2 }
  root_point _ := rfl

/-- The maps of roots of such a morphism are those given. -/
theorem rootMap_homOfRootFamily (h : GlobalChain.Hom A.chain B.chain) (r : RootFamily A B h)
    (hr : ∀ c, IsRootMap h r c) {D : GlobalCut A.chain.operation}
    {c : GlobalCut B.chain.operation} (e : D = c.lift h.operation) (x : A.rootModule D) :
    RootedGlobalChain.Hom.rootMap (homOfRootFamily h r hr) e x = r e x :=
  rfl

/-- The maps of roots of a morphism are root maps. -/
theorem isRootMap_rootMap (g : RootedGlobalChain.Hom A B) (c : GlobalCut B.chain.operation) :
    IsRootMap g.chain (fun e => g.rootMap e) c :=
  fun e => ⟨g.span_range_rootMap e, g.square_rootMap e (congrArg Subtype.val e).le⟩

section Invertible

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, w} L}
  {B₀ : RootedColourChain.{u, w} k H X}

instance (B₀ : RootedColourChain.{u, w} k H X) (D : RootSet B₀.colourChain.chain.operation) :
    Module.Invertible B₀.colourChain.chain.algebra (B₀.rootModule D) :=
  B₀.point.invertible D

/-- The relative determinant of a run of a chain with roots is invertible. -/
theorem invertible_runDet (B₀ : RootedColourChain.{u, w} k H X)
    (D : RootSet B₀.colourChain.chain.operation) :
    Module.Invertible B₀.colourChain.chain.algebra (B₀.colourChain.chain.RunDet D) :=
  Module.Invertible.congr (LinearEquiv.ofBijective (B₀.square D) (B₀.point.square_bijective D))

omit [Algebra.FiniteType k H] in
/-- Two ratios of roots have a product. -/
theorem exists_isRatioProduct {B₁ : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A.chain B₁) (D : RootSet B₁.chain.operation) (u v : f.RootRatio D) :
    ∃ w, f.IsRatioProduct D u v w := by
  let s : A.rootModule (f.cutBefore D) →ₗ[A.chain.algebra] A.rootModule (f.cutBefore D)
      →ₗ[A.chain.algebra] A.lineModule (f.cutBefore D) := A.square (f.cutBefore D)
  have hs : Function.Surjective (TensorProduct.lift s) := A.square_surjective _
  let e := LinearEquiv.ofBijective _ (Module.Invertible.bijective_of_surjective hs)
  let t : A.rootModule (f.cutAfter D) →ₗ[A.chain.algebra] A.rootModule (f.cutAfter D)
      →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) := A.square (f.cutAfter D)
  let w : A.lineModule (f.cutBefore D) →ₗ[A.chain.algebra] A.lineModule (f.cutAfter D) :=
    TensorProduct.lift (t.compl₁₂ u v) ∘ₗ e.symm.toLinearMap
  refine ⟨w, fun x y => ?_⟩
  have hx : e.symm (s x y) = x ⊗ₜ[A.chain.algebra] y :=
    e.injective ((e.apply_symm_apply _).trans (TensorProduct.lift.tmul x y).symm)
  exact (congrArg (TensorProduct.lift (t.compl₁₂ u v)) hx).trans (TensorProduct.lift.tmul _ _)

variable (f : RootedCrossChain χ A B₀) (hf : Function.Bijective f.chain.map.hom.toRingHom)
include hf

/-- Ratios of roots go bijectively to the root of a run. -/
theorem bijective_crossRoot (D : RootSet B₀.colourChain.chain.operation) :
    Function.Bijective (f.root D) :=
  have := invertible_linearMap (R := A.chain.algebra) (M := A.rootModule (f.chain.cutBefore D))
    (M' := A.rootModule (f.chain.cutAfter D))
  bijective_of_span_range hf _ (f.span_root D)

/-- Ratios of the line go bijectively to the relative determinant of a run. -/
theorem bijective_ratio (hχ : IsDetRatio χ) (D : RootSet B₀.colourChain.chain.operation) :
    Function.Bijective (χ f.chain D) :=
  have : Module.Invertible A.chain.algebra (f.chain.LineRatio L D.before D.after rfl rfl) :=
    invertible_linearMap (M := A.lineModule (f.chain.cutBefore D))
      (M' := A.lineModule (f.chain.cutAfter D))
  have := invertible_runDet B₀ D
  bijective_of_span_range hf _ (hχ.span_range f.chain D)

end Invertible

section Step

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, w} L}
  {B₀ : RootedColourChain.{u, w} k H X} {h : GlobalChain.Hom A.chain B.chain}
  {f : RootedCrossChain χ B B₀} {D : RootSet B₀.colourChain.chain.operation}
  {t : (f.chain.precomp h).RootRatio D →ₛₗ[(f.chain.precomp h).map.hom.toRingHom]
    B₀.rootModule D}
  {rb : A.rootModule ((f.chain.precomp h).cutBefore D) →ₛₗ[h.map.hom.toRingHom]
    B.rootModule (f.chain.cutBefore D)}

/-- The maps of roots at the ends of a run carry the one map to the root of the run to the
other. -/
def IsStep (f : RootedCrossChain χ B B₀) (h : GlobalChain.Hom A.chain B.chain)
    (D : RootSet B₀.colourChain.chain.operation)
    (t : (f.chain.precomp h).RootRatio D →ₛₗ[(f.chain.precomp h).map.hom.toRingHom]
      B₀.rootModule D)
    (rb : A.rootModule ((f.chain.precomp h).cutBefore D) →ₛₗ[h.map.hom.toRingHom]
      B.rootModule (f.chain.cutBefore D))
    (ra : A.rootModule ((f.chain.precomp h).cutAfter D) →ₛₗ[h.map.hom.toRingHom]
      B.rootModule (f.chain.cutAfter D)) : Prop :=
  ∀ u U, (∀ x, U (rb x) = ra (u x)) → f.root D U = t u

/-- The map after a run is determined by the one before it. -/
theorem rootStep_unique (hf : Function.Bijective f.chain.map.hom.toRingHom)
    (hrb : Submodule.span B.chain.algebra (Set.range rb) = ⊤)
    {ra ra' : A.rootModule ((f.chain.precomp h).cutAfter D) →ₛₗ[h.map.hom.toRingHom]
      B.rootModule (f.chain.cutAfter D)}
    (hra : IsStep f h D t rb ra) (hra' : IsStep f h D t rb ra') : ra = ra' := by
  obtain ⟨n, ξ, e, he⟩ :=
    exists_sum_dual_eq_one A.chain.algebra (A.rootModule ((f.chain.precomp h).cutBefore D))
  refine LinearMap.ext fun y => ?_
  have key : ∀ u, transfer hrb ra u = transfer hrb ra' u := fun u =>
    (bijective_crossRoot f hf D).1 ((hra u _ (transfer_apply hrb ra u)).trans
      (hra' u _ (transfer_apply hrb ra' u)).symm)
  have key' : ∀ i, ra (ξ i (e i) • y) = ra' (ξ i (e i) • y) := fun i => by
    have := LinearMap.congr_fun (key ((ξ i).smulRight y)) (rb (e i))
    rwa [transfer_apply, transfer_apply, LinearMap.smulRight_apply] at this
  calc ra y = ∑ i, ra (ξ i (e i) • y) := by rw [← map_sum, ← Finset.sum_smul, he, one_smul]
    _ = ra' y := by
      rw [Finset.sum_congr rfl fun i _ => key' i, ← map_sum, ← Finset.sum_smul, he, one_smul]

/-- There is a map after a run for each one before it; it spans and respects the squares when
that one does. -/
theorem exists_rootStep (hχ : IsDetRatio χ) (hf : Function.Bijective f.chain.map.hom.toRingHom)
    (ht : Submodule.span B₀.colourChain.chain.algebra (Set.range t) = ⊤)
    (htsq : (f.chain.precomp h).RootSquaresTo t (B₀.square D) (χ (f.chain.precomp h) D))
    (hrb : Submodule.span B.chain.algebra (Set.range rb) = ⊤)
    {hb : ((f.chain.precomp h).cutBefore D).1 ≤ (f.chain.cutBefore D).1.lift h.operation}
    (hrbsq : ∀ x y, RootedGlobalChain.lineMap h hb (A.square _ x y) =
      B.square _ (rb x) (rb y))
    (ha : ((f.chain.precomp h).cutAfter D).1 ≤ (f.chain.cutAfter D).1.lift h.operation) :
    ∃ ra, IsStep f h D t rb ra ∧ Submodule.span B.chain.algebra (Set.range ra) = ⊤ ∧
      ∀ x y, RootedGlobalChain.lineMap h ha (A.square _ x y) = B.square _ (ra x) (ra y) := by
  have hj := bijective_crossRoot f hf D
  let inv := Function.surjInv hj.2
  have hinv : ∀ z, f.root D (inv z) = z := Function.surjInv_eq hj.2
  let Ψ : (f.chain.precomp h).RootRatio D →ₛₗ[h.map.hom.toRingHom] f.chain.RootRatio D :=
    { toFun := fun u => inv (t u)
      map_add' := fun u v => hj.1 (by rw [map_add (f.root D), hinv, hinv, hinv, map_add])
      map_smul' := fun r u => hj.1 (by
        rw [map_smulₛₗ (f.root D), hinv, hinv, map_smulₛₗ t]
        rfl) }
  have hΨ : Submodule.span B.chain.algebra (Set.range Ψ) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have hv : ∀ z ∈ Submodule.span B₀.colourChain.chain.algebra (Set.range t),
        inv z ∈ Submodule.span B.chain.algebra (Set.range Ψ) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨u, rfl⟩ := hz
        exact Submodule.subset_span ⟨u, rfl⟩
      | zero => rw [show inv 0 = 0 from hj.1 (by rw [hinv, map_zero])]; exact zero_mem _
      | add a b _ _ ha hb =>
        rw [show inv (a + b) = inv a + inv b from hj.1 (by rw [hinv, map_add, hinv, hinv])]
        exact add_mem ha hb
      | smul c a _ ha =>
        obtain ⟨c', rfl⟩ := hf.2 c
        rw [show inv (f.chain.map.hom.toRingHom c' • a) = c' • inv a from
          hj.1 (by rw [hinv, map_smulₛₗ, hinv])]
        exact Submodule.smul_mem _ _ ha
    have := hv (f.root D v) (ht ▸ Submodule.mem_top)
    rwa [show inv (f.root D v) = v from hj.1 (hinv _)] at this
  obtain ⟨ra, hra, -⟩ := existsUnique_map_of_ratioMap rb Ψ
  refine ⟨ra, fun u U hU => ?_, span_range_map_of_ratioMap hrb hΨ hra, ?_⟩
  · rw [show U = Ψ u from LinearMap.ext_on hrb (by rintro _ ⟨x, rfl⟩; rw [hU, hra])]
    exact hinv _
  obtain ⟨n, ξ, e, he⟩ :=
    exists_sum_dual_eq_one A.chain.algebra (A.rootModule ((f.chain.precomp h).cutBefore D))
  let lb := RootedGlobalChain.lineMap (A := B) (A' := A) h
    (D := (f.chain.precomp h).cutBefore D) (c := f.chain.cutBefore D) hb
  let la := RootedGlobalChain.lineMap (A := B) (A' := A) h
    (D := (f.chain.precomp h).cutAfter D) (c := f.chain.cutAfter D) ha
  have key : ∀ (u v : (f.chain.precomp h).RootRatio D) x y, la (A.square _ (u x) (v y)) =
    B.square _ (ra (u x)) (ra (v y)) := by
    intro u v x y
    obtain ⟨w', hw'⟩ := exists_isRatioProduct (f.chain.precomp h) D u v
    obtain ⟨W, hW⟩ := exists_isRatioProduct f.chain D (Ψ u) (Ψ v)
    let W₀ : B.lineModule (f.chain.cutBefore D) →ₗ[B.chain.algebra]
        B.lineModule (f.chain.cutAfter D) :=
      transfer (RootedGlobalChain.span_range_lineMap h hb) la w'
    have hW₀ : ∀ z, W₀ (lb z) = la (w' z) := transfer_apply _ _ _
    have e₁ : χ f.chain D W = χ f.chain D W₀ := by
      refine (f.root_square D _ _ W hW).symm.trans ?_
      refine (congrArg (B₀.square D)
        (congrArg₂ (TensorProduct.tmul _) (hinv (t u)) (hinv (t v)))).trans ?_
      exact (htsq u v w' hw').trans (hχ.precomp f.chain h D w' W₀ hW₀)
    have e₂ : W = W₀ := (bijective_ratio f hf hχ D).1 e₁
    rw [← hra, ← hra, ← hW, ← hrbsq, e₂, ← hw']
    exact (hW₀ _).symm
  intro x y
  have hx : ∀ z : A.rootModule ((f.chain.precomp h).cutAfter D), z = ∑ i, (ξ i).smulRight z (e i) :=
    fun z => by
    simp only [LinearMap.smulRight_apply, ← Finset.sum_smul, he, one_smul]
  rw [hx x, hx y]
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key _ _ _ _

end Step

end LanglandsSpectral

end
