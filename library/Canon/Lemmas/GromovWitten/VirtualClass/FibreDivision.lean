/-
Division by `z - z₀` on the fibre curves of a stable map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Division
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMap
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius

/-!
# Division by `z - z₀` on a fibre curve

A stable map `f` of degree `d` to the sphere is not ramified over a point `z₀` over which `d` points
lie, none of them a node.  So the regular differentials with values in `f^* O(1)`, divided by
`z - z₀`, are those with simple poles at these points.  They are read on a stable curve which is the
domain of `f` and has the points over `z₀` among its marked points.

## Main definitions

* `GromovWitten.FixedMaps.polePull`: differentials with simple poles under isomorphisms.
* `GromovWitten.FixedMaps.StableMap.fibreDivision`: the isomorphism given by division.

## Main results

* `GromovWitten.FixedMaps.isUnramifiedOver_of_ncard`
-/

open Filter Function Set Topology OnePoint StableMappingClass.Moduli RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

section Pull

variable {n n' : ℕ} {C : NodalCurve n} {D : NodalCurve n'} [Nonempty C.carrier]
  {e : Biholomorph C.carrier D.carrier} {S : Set C.carrier} {S' : Set D.carrier}

/-- The pull-back of a differential with simple poles along an isomorphism of nodal curves. -/
theorem polePull_mem (hn : Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs) (hS' : S'.Finite)
    (hS : e.toEquiv ⁻¹' S' = S) {θ : atlas ℂ D.carrier → ℂ → ℂ} (hθ : θ ∈ poleForms D.node S') :
    pullForm e.toEquiv θ ∈ poleForms C.node S := by
  have hi := (biholHomeomorph e).isOpenEmbedding
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.toEquiv := e.mdifferentiable_toFun
  have hr : ∀ {x r}, HasSimpleResidue θ (e.toEquiv x) r →
      HasSimpleResidue (pullForm e.toEquiv θ) x r := fun h => h.pullForm hi hd hθ.1
  have hb : e.toEquiv ⁻¹' (branches D.node ∪ S')ᶜ = (branches C.node ∪ S)ᶜ := by
    rw [preimage_compl, preimage_union, hS]
    congr 2
    ext x
    rw [mem_preimage, mem_branches_iff, mem_branches_iff, ← hn, exists_mem_image]
    refine exists_congr fun w => and_congr_right fun _ => ?_
    rw [Sym2.mem_map]
    exact ⟨fun ⟨y, hy, h⟩ => e.toEquiv.injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  refine ⟨hb ▸ pullForm_mem_formsOn hi hd ((((finite_range _).union (finite_range _)).union
    hS').isClosed.isOpen_compl) hθ.1, fun k => ?_, fun x hx =>
      (hθ.2.2 (e.toEquiv x) (hS.ge hx)).imp fun r h => hr h⟩
  obtain ⟨k', hk'⟩ := hn.le ⟨_, ⟨k, rfl⟩, rfl⟩
  obtain ⟨r, h1, h2⟩ := hθ.2.1 k'
  rcases Sym2.eq_iff.1 hk' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3] at h1 <;> rw [h4] at h2
  · exact ⟨r, hr h1, hr h2⟩
  · exact ⟨-r, hr h2, by rw [neg_neg]; exact hr h1⟩

/-- The isomorphism of the spaces of differentials with simple poles that an isomorphism of nodal
curves gives. -/
def polePull (hn : Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs) (hS' : S'.Finite)
    (hS : e.toEquiv ⁻¹' S' = S) : poleForms D.node S' ≃ₗ[ℂ] poleForms C.node S :=
  have : Nonempty D.carrier := Nonempty.map e.toEquiv ‹_›
  have hn' : Sym2.map (biholSymm e).toEquiv '' D.nodePairs = C.nodePairs := by
    rw [← hn, ← image_comp]
    simp [biholSymm, Sym2.map_map, comp_def]
  .ofLinearMap ((pullForm e.toEquiv).restrict fun _ => polePull_mem hn hS' hS)
    ((pullForm e.toEquiv.symm).restrict fun _ => polePull_mem (e := biholSymm e) hn'
      (hS ▸ hS'.preimage e.toEquiv.injective.injOn) (by
        rw [← hS]
        exact e.toEquiv.symm_preimage_preimage S'))
    (LinearMap.ext fun θ => Subtype.ext (by
      refine (pullForm_comp (i := e.toEquiv.symm) e.mdifferentiable_toFun e.mdifferentiable_invFun
        θ.2.1).symm.trans ?_
      exact (congrArg (pullForm · _) e.toEquiv.symm_comp_self).trans (pullForm_id θ.2.1)))
    (LinearMap.ext fun θ => Subtype.ext (by
      refine (pullForm_comp (i := e.toEquiv) e.mdifferentiable_invFun e.mdifferentiable_toFun
        θ.2.1).symm.trans ?_
      exact (congrArg (pullForm · _) e.toEquiv.self_comp_symm).trans (pullForm_id θ.2.1)))

end Pull

section Unramified

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {z₀ : ℂ} {d : ℕ}

/-- A map whose general fibres have `d` points is **not ramified over a point over which there are
`d` points**, none of them a branch of a node. -/
theorem isUnramifiedOver_of_ncard (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hd : {q | (φ ⁻¹' {q}).ncard ≠ d}.Finite)
    (hfin : (φ ⁻¹' {(z₀ : OnePoint ℂ)}).Finite) (hcard : (φ ⁻¹' {(z₀ : OnePoint ℂ)}).ncard = d)
    (hb : ∀ y, φ y = z₀ → y ∉ branches node) : IsUnramifiedOver node φ z₀ := by
  refine ⟨hφ, hn, hfin, hb, fun y hy => ?_⟩
  set A : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -z₀] (by simp)
  have hA (c : ℂ) : A • (c : OnePoint ℂ) = if c - z₀ = 0 then ∞ else ((c - z₀)⁻¹ : ℂ) := by
    rw [smul_some_eq_ite]
    simp [A, Matrix.GeneralLinearGroup.mkOfDetNeZero, sub_eq_add_neg]
  have hA0 : A • (z₀ : OnePoint ℂ) = ∞ := by rw [hA, if_pos (sub_self z₀)]
  have hpre (q : OnePoint ℂ) : (fun x => A • φ x) ⁻¹' {A • q} = φ ⁻¹' {q} :=
    ext fun x => smul_left_cancel_iff A
  have h1 := order_coordinate_eq_neg_one (f := fun x => A • φ x) ((mdifferentiable_smul A).comp hφ)
    (d := d) (fun h => ?_) ((hd.image (A • ·)).subset fun q hq => ⟨A⁻¹ • q, ?_, smul_inv_smul A q⟩)
    (by rw [← hA0, hpre, hcard]) (x := y) ((congrArg (A • ·) hy).trans hA0)
  · have h2 : (fun x => coordinate (A • φ x)) ∘ (chartAt ℂ y).symm =ᶠ[𝓝 (chartAt ℂ y y)]
        ((fun x => coordinate (φ x) - z₀) ∘ (chartAt ℂ y).symm)⁻¹ := by
      filter_upwards [((chartAt ℂ y).continuousAt_symm (mem_chart_target ℂ y)).preimage_mem_nhds
        ((isOpen_ne.preimage hφ.continuous).mem_nhds (x := (chartAt ℂ y).symm (chartAt ℂ y y)) (by
          rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
          exact fun h => OnePoint.coe_ne_infty z₀ (hy.symm.trans h)))] with w hw
      obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1 hw
      simp only [comp_apply, Pi.inv_apply, ← hc, hA, coordinate_coe]
      split_ifs with h
      exacts [by rw [h, inv_zero]; rfl, rfl]
    have h3 := (meromorphicOrderAt_congr (h2.filter_mono nhdsWithin_le_nhds)).symm.trans h1
    rw [meromorphicOrderAt_inv] at h3
    exact neg_injective h3
  · rw [h] at hcard
    exact ((ncard_eq_zero hfin).1 hcard).le hy
  · rw [mem_ofPred_eq, ← hpre, smul_inv_smul]
    exact hq

end Unramified

namespace StableMap

variable {g n N d : ℕ} {f : StableMap g n d} {C : StableNodalCurve g N} {S : Set (Fin N)} {z₀ : ℂ}
  {e : Biholomorph C.carrier f.curve.carrier}

/-- A stable map is not ramified over a point over which there are `d` marked points. -/
theorem isUnramifiedOver (hn : Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs)
    (hf : f.toFun ⁻¹' {(z₀ : OnePoint ℂ)} = (fun i => e.toEquiv (C.mark i)) '' S)
    (hS : S.ncard = d) : IsUnramifiedOver f.curve.node f.toFun z₀ := by
  refine isUnramifiedOver_of_ncard f.mdifferentiable f.toFun_node f.finite_ncard_ne
    (hf ▸ (toFinite S).image _) ?_ fun y hy hb => ?_
  · rw [hf]
    exact (ncard_image_of_injective _ (e.toEquiv.injective.comp C.injective_mark)).trans hS
  · obtain ⟨i, -, rfl⟩ := hf.le hy
    rw [mem_branches_iff, ← hn, exists_mem_image] at hb
    obtain ⟨w, hw, hiw⟩ := hb
    obtain ⟨x, hx, h⟩ := Sym2.mem_map.1 hiw
    rw [e.toEquiv.injective h] at hx
    exact mark_notMem_branchSet C i (mem_branches_iff (C := toNodalCurve C).2 ⟨w, hw, hx⟩)

/-- **Division by `z - z₀` on a curve marked by the fibre over `z₀`**, for a stable map: the regular
differentials with values in `f^* O(1)` become those with simple poles at the marks over `z₀`. -/
def fibreDivision (hn : Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs)
    (hf : f.toFun ⁻¹' {(z₀ : OnePoint ℂ)} = (fun i => e.toEquiv (C.mark i)) '' S)
    (hS : S.ncard = d) :
    lineForms f.curve.node f.toFun 1 ≃ₗ[ℂ] poleForms C.node (C.mark '' S) :=
  have := nonempty_carrier C
  (isUnramifiedOver hn hf hS).divideForms.trans (polePull (C := toNodalCurve C) (e := e) hn
    (hf ▸ (toFinite S).image _) (by
      rw [hf, ← image_image e.toEquiv]
      exact e.toEquiv.preimage_image _))

theorem coe_fibreDivision (hn : Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs)
    (hf : f.toFun ⁻¹' {(z₀ : OnePoint ℂ)} = (fun i => e.toEquiv (C.mark i)) '' S) (hS : S.ncard = d)
    (θ : lineForms f.curve.node f.toFun 1) :
    (fibreDivision hn hf hS θ : atlas ℂ C.carrier → ℂ → ℂ) =
      pullForm e.toEquiv (divideForm f.toFun z₀ θ) :=
  rfl

end StableMap

end GromovWitten.FixedMaps
