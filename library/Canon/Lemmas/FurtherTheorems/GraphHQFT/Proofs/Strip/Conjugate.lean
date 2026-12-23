/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConjugateIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.OnModel
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry

/-!
# The exterior of a conjugated graph

The conjugation of a part of a coloured cobordism changes the map to `X` by a self-map that
conjugates the fundamental group.  The degrees of paths are those for the old map, if loops at the
base point are added to the paths to it.

## Main definitions

* `FurtherTheory.GraphHQFT.conjugatePath`: paths to the base point for the changed map.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.conjugateOn`: the choice for the conjugate.

## Main results

* `FurtherTheorems.GraphHQFT.Region.sum_congr_deg`: the state sum of a region depends on degrees only.
* `FurtherTheory.GraphHQFT.deg_conjugatePath`: the degrees of paths.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.sum_conjugateOn`: the state sum of the exterior.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum TopologicalSpace
open FurtherTheorems.GraphHQFT (Region)
open DefectTQFT.SurgeryHQFT (holonomy_trans_loops)
open FieldTheoryResults.RimSystem (pathsDegree)
open scoped Manifold

universe w w' v' v u

noncomputable section

/-- The state sum of a region depends on the degrees of paths off the graph only. -/
theorem FurtherTheorems.GraphHQFT.Region.sum_congr_deg {X : Type v'} [TopologicalSpace X] {x : X}
    {P : Region X x} {g : C(↥P.graphᶜ, X)} {η : ∀ q, Path (g q) x} {G : Type w'} [Group G]
    {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
    {R : Reps k γ} [Nonempty R.Label] (hP : P.IsRegular) (hγ : γ.IsGFusion k)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) (h : ∀ {a b : ↥P.graphᶜ} (p : Path a b),
      (pathsDegree φ g η).deg p = (pathsDegree φ P.map P.path).deg p)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k} (hΨ : P.IsWeight R Ψ) :
    (P.withMap P.graph g η).sum φ R Ψ = P.sum φ R Ψ := by
  obtain ⟨S, -⟩ := hP.exists_system φ
  let S' : (P.withMap P.graph g η).System φ :=
    { S with degree_free := fun p => (S.degree_free p).trans (by rw [← h]; rfl) }
  rw [sum_eq_value hP hγ hc S hΨ, sum_eq_value (hP.withMap hP.graph_inter_subset hP.vertex_notMem)
    hγ hc S' hΨ]
  rfl

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- The holonomies for a map followed by a self-map that conjugates the fundamental group. -/
theorem InnerMap.holonomy_comp {c : G} (h : InnerMap φ c) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, X)) {a b : Y} (η : Path (g a) x) (η' : Path (g b) x) (p : Path a b) :
    holonomy φ (h.1.1.comp g) ((η.map h.1.1.continuous).cast rfl (h.1.2 x rfl).symm)
      ((η'.map h.1.1.continuous).cast rfl (h.1.2 x rfl).symm) p =
        c * holonomy φ g η η' p * c⁻¹ := by
  refine Eq.trans ?_ (h.elem (.mk ((η.symm.trans (p.map g.continuous)).trans η')))
  refine congrArg (fun l : Path x x => φ (FundamentalGroup.Concat.mk l)) (a₂ := (((η.symm.trans
    (p.map g.continuous)).trans η').map h.1.1.continuous).cast (h.1.2 x rfl).symm
      (h.1.2 x rfl).symm) (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.map_coe, Path.cast_coe, Path.symm_apply, Function.comp_apply]
  split_ifs <;> rfl

section Paths

variable {Y : Type} [TopologicalSpace Y]

/-- Maps and paths that agree along a path have the same holonomy. -/
theorem holonomy_eq_of_apply_eq {g g' : C(Y, X)} {a b : Y} {η : Path (g a) x} {θ : Path (g b) x}
    {η' : Path (g' a) x} {θ' : Path (g' b) x} (p : Path a b) (hη : ∀ t, η t = η' t)
    (hθ : ∀ t, θ t = θ' t) (hg : ∀ t, g (p t) = g' (p t)) :
    holonomy φ g η θ p = holonomy φ g' η' θ' p := by
  refine congrArg (fun l : Path x x => φ (FundamentalGroup.Concat.mk l))
    (Path.ext (funext fun t => ?_))
  simp only [Path.trans_apply, Path.map_coe, Path.symm_apply, Function.comp_apply, hη, hθ, hg]

variable {A : Set Y} {κ : G} (α : InnerMap φ κ) (D : Clopens Y) {g : BasedMap X x Y A}
  (η : ∀ q, Path (g.1 q) x) (c : Path x x) (l : Y → Path x x)

open scoped Classical in
/-- Paths to the base point for a map that is changed on `D` by a self-map of `X`. -/
def conjugatePath (q : Y) : Path ((piecewiseMap D (compMap α.1 g) g).1 q) x :=
  if h : q ∈ D then (((η q).map α.1.1.continuous).cast (if_pos h) (α.1.2 x rfl).symm).trans
    (c.trans (l q).symm)
  else (η q).cast (if_neg h) rfl

variable {l c}

/-- **The degrees of paths are those for the old map**, if the loops `l` are added. -/
theorem deg_conjugatePath (hc : φ (.mk c) = κ) (hl : ∀ q ∉ D, l q = .refl x) {a b : Y}
    (p : Path a b) : (pathsDegree φ (piecewiseMap D (compMap α.1 g) g).1 fun q =>
        (conjugatePath α D η c l q).trans (l q)).deg p = (pathsDegree φ g.1 η).deg p := by
  have hp := mem_clopens_iff p D
  have hb := hp 1
  rw [p.target] at hb
  refine (holonomy_trans_loops φ _ (conjugatePath α D η c l a) (conjugatePath α D η c l b) (l a)
    (l b) p).trans ?_
  by_cases ha : a ∈ D
  · have h : ∀ q (_ : q ∈ D) t, conjugatePath α D η c l q t =
        (((η q).map α.1.1.continuous).cast rfl (α.1.2 x rfl).symm).trans (c.trans (l q).symm) t :=
      fun q hq t => by
        refine (congrArg (fun γ : Path _ x => γ t) (dif_pos hq)).trans ?_
        simp [Path.trans_apply]
    have hq : ∀ q, φ (.mk (c.trans (l q).symm)) = κ * (φ (.mk (l q)))⁻¹ := fun q => by
      rw [← hc, ← map_inv, ← map_mul, FundamentalGroup.Concat.inv_mk,
        FundamentalGroup.Concat.mk_mul_mk]
    rw [holonomy_eq_of_apply_eq (g' := α.1.1.comp g.1) p (h a ha) (h b (hb.2 ha))
      fun t => if_pos ((hp t).2 ha), holonomy_trans_loops, α.holonomy_comp, hq, hq]
    show _ = holonomy φ g.1 (η a) (η b) p
    group
  · have h : ∀ q (_ : q ∉ D) t, conjugatePath α D η c l q t = η q t := fun q hq t =>
      congrArg (fun γ : Path _ x => γ t) (dif_neg hq)
    have h₁ : φ (.mk (.refl x)) = 1 := map_one φ
    rw [holonomy_eq_of_apply_eq (g' := g.1) p (h a ha) (h b (mt hb.1 ha))
      fun t => if_neg (mt (hp t).1 ha), hl a ha, hl b (mt hb.1 ha), h₁, inv_one, one_mul, mul_one]
    rfl

/-- These paths follow the images of the same paths. -/
theorem mk_conjugatePath {p q : Y} (hp : p ∈ A) (τ : Path p q)
    (hη : (η q).Homotopic ((τ.map g.1.continuous).cast (g.2 p hp).symm rfl).symm)
    (hq : q ∈ D → φ (.mk (l q)) = φ (.mk c)) :
    Path.Homotopic.Quotient.mk (conjugatePath α D η c l q) =
      .mk ((τ.map (piecewiseMap D (compMap α.1 g) g).1.continuous).cast
        ((piecewiseMap D (compMap α.1 g) g).2 p hp).symm rfl).symm := by
  have hD := mem_clopens_iff τ D
  have hb := hD 1
  rw [τ.target] at hb
  have aux : ∀ {y y' z : X} (e : y = y') (e' : x = z) {γ γ' : Path y' z}, γ.Homotopic γ' →
      (γ.cast e e').Homotopic (γ'.cast e e') := by
    rintro _ _ _ rfl rfl γ γ' h
    exact h
  by_cases h : q ∈ D
  · have h₁ : φ (.mk (c.trans (l q).symm)) = φ (.mk (.refl x)) := by
      rw [← FundamentalGroup.Concat.mk_mul_mk, ← FundamentalGroup.Concat.inv_mk, map_mul, map_inv,
        hq h, mul_inv_cancel]
      exact (map_one φ).symm
    refine (congrArg Path.Homotopic.Quotient.mk (dif_pos h)).trans ((Path.Homotopic.Quotient.eq.2
      (((aux (if_pos h) (α.1.2 x rfl).symm (hη.map α.1.1)).hcomp (Path.Homotopic.Quotient.eq.1
        (MulOpposite.op_injective (φ.injective h₁)))).trans (Path.Homotopic.trans_refl _))).trans
          (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))))
    exact (if_pos ((hD _).2 (hb.1 h))).symm
  · refine (congrArg Path.Homotopic.Quotient.mk (dif_neg h)).trans ((Path.Homotopic.Quotient.eq.2
      (aux (if_neg h) rfl hη)).trans
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))))
    exact (if_neg (mt (hD _).1 (mt hb.2 h))).symm

end Paths

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C}
  [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre} {M N : ColouredSurface S φ}
  (κ : G)

section Ends

variable {P : ColouredXGraph S φ} {D : Clopens P.space.W}

/-- A map for the conjugate of a part. -/
def conjugateRep (D : Clopens P.space.W) (g : P.mapClass.Rep) : (P.conjugateOn κ D).mapClass.Rep :=
  ⟨piecewiseMap (P.offGraph D) (compMap (conjugationMap φ κ).2.1 g.1) g.1,
    congrArg₂ (piecewiseClass _) (congrArg (compClass _) g.2) g.2⟩

/-- The choice at an end for the conjugate of a part off the boundary. -/
def ColouredSurface.EndIso.Choice.conjugateOn {o : Bool} {r : M.EndIso P o} {a : Frame M}
    {g : P.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x} (e : r.Choice a g η)
    (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W)) (c : Path x x)
    (l : ↥P.graph.supportᶜ → Path x x) : (r.conjugateOn κ hD).Choice a (conjugateRep κ D g)
      (conjugatePath (conjugationMap φ κ).2 (P.offGraph D) η c l) where
  map_eq m w hw := by
    refine (if_neg fun h => ?_).trans (e.map_eq m w hw)
    exact disjoint_left.1 hD h (hw ▸ r.mem_boundary m.1)
  path_eq m w hw t := by
    refine (congrArg (fun γ : Path _ x => γ t) (dif_neg fun h => ?_)).trans (e.path_eq m w hw t)
    exact disjoint_left.1 hD h (hw ▸ r.mem_boundary m.1)
  point := e.point
  track := e.track
  mapsTrack := e.mapsTrack

end Ends

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] {P : ColouredCobordism M N} {a : Frame M} {b : Frame N}
  {D : Clopens P.space.W} (hD : Disjoint (D : Set P.space.W) ((𝓡∂ (2 + 1)).boundary P.space.W))

namespace ColouredCobordism.Choice

variable (d : P.Choice a b) {c : Path x x} {l : ↥P.graph.supportᶜ → Path x x}
  (hl : ∀ e, P.graph.copy e ∈ P.offGraph D → φ (.mk (l (P.graph.copy e))) = φ (.mk c))

/-- **The choice for the conjugate of a part off the boundary.** -/
def conjugateOn : (P.conjugateOn κ hD).Choice a b where
  map := conjugateRep κ D d.map
  path := conjugatePath (conjugationMap φ κ).2 (P.offGraph D) d.path c l
  source := d.source.conjugateOn κ hD c l
  target := d.target.conjugateOn κ hD c l
  point := d.point
  track := d.track
  path_copy e := by
    have h := d.path_copy e
    obtain ⟨τ, hτ⟩ := Path.Homotopic.Quotient.mk_surjective (d.track e)
    rw [← hτ] at h ⊢
    exact mk_conjugatePath (conjugationMap φ κ).2 (P.offGraph D) d.path (d.point e).2 τ
      (Path.Homotopic.Quotient.eq.1 h) (hl e)
  strips := d.strips
  strips_eq := d.strips_eq
  rises := d.rises

/-- **The exterior of the conjugated graph has the state sum of the exterior of the graph**, if the
loops are added to the paths to the base point. -/
theorem sum_conjugateOn {R : Reps k γ} [Nonempty R.Label] (hd : d.region.IsRegular)
    (hγ : γ.IsGFusion k) (hR : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hc : φ (.mk c) = (conjugationMap φ κ).1) (hl' : ∀ q ∉ P.offGraph D, l q = .refl x)
    {Ψ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΨ : d.region.IsWeight R Ψ) :
    ((d.conjugateOn κ hD hl).region.withMap d.region.graph (d.conjugateOn κ hD hl).map.1.1 fun q =>
      ((d.conjugateOn κ hD hl).path q).trans (l q)).sum φ R Ψ = d.region.sum φ R Ψ :=
  Region.sum_congr_deg hd hγ hR (fun p =>
    deg_conjugatePath (conjugationMap φ κ).2 (P.offGraph D) d.path hc hl' p) hΨ

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
