/-
Families of vectors of `H¹(C, f^* O(-1))` on the domain of the stable map itself.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreVectors

/-!
# Vectors on the domain of a stable map

The domain of a stable map `f` with the points of three fibres as marked points is a stable curve.
On this curve itself the families of vectors of `H¹(C, f^* O(-1))` are read as linear forms on the
differentials with simple poles over the first of the three points.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.NumbersFibres.vector`: the linear forms.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreVector.exists_vector`: all marked domains of `f` are of
  this kind, up to isomorphism.
-/

open Function Set RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {ι : Type} {g n d : ℕ} {f : StableMap g n d} {q : Fin 3 → OnePoint ℂ} {z₀ : ℂ}
  {x : Fin (3 * d) → f.curve.carrier}

namespace NumbersFibres

/-- The identity presents the domain as marked by the fibres. -/
theorem isFibreIso (h : f.NumbersFibres q x) : f.IsFibreIso h.curve q (biholRefl _) :=
  ⟨(congrArg (· '' _) Sym2.map_id).trans (image_id _), h.mark_castAdd, fun i =>
    (h.preimage_eq i).trans (congrArg range (funext fun _ => (h.mark_natAdd _).symm))⟩

/-- The stable map is a map of its marked domain. -/
theorem isFibreMap (h : f.NumbersFibres q x) : IsFibreMap h.curve q f.toFun :=
  ⟨f.mdifferentiable, f.toFun_node, f.finite_ncard_ne, h.isFibreIso.fibre⟩

theorem coe_division (h : f.NumbersFibres q x) (h0 : q 0 = z₀)
    (θ : lineForms f.curve.node f.toFun 1) :
    (h.isFibreIso.division h0 θ : atlas ℂ f.curve.carrier → ℂ → ℂ) = divideForm f.toFun z₀ θ :=
  pullForm_id (h.isFibreIso.divideForm_mem h0 θ).1

/-- The family `v` of vectors of `H¹(C, f^* O(-1))` **read on the domain itself**. -/
def vector (h : f.NumbersFibres q x) (h0 : q 0 = z₀) (v : ι → f.Obstruction) :
    ι → Module.Dual ℂ (poleForms h.curve.node (h.curve.mark '' zeroMarks n d)) :=
  fun i => v i ∘ₗ (h.isFibreIso.division h0).symm.toLinearMap

theorem isFibreVector (h : f.NumbersFibres q x) (h0 : q 0 = z₀) (v : ι → f.Obstruction) :
    IsFibreVector v q z₀ (h.vector h0 v) :=
  h.isFibreIso.exists_isFibreVector h0 v

/-- Linear forms on the domain are a family of vectors. -/
theorem exists_vector_eq (h : f.NumbersFibres q x) (h0 : q 0 = z₀)
    (ν : ι → Module.Dual ℂ (poleForms h.curve.node (h.curve.mark '' zeroMarks n d))) :
    ∃ w, h.vector h0 w = ν :=
  ⟨fun j => ν j ∘ₗ (h.isFibreIso.division h0).toLinearMap, funext fun j => LinearMap.ext fun η =>
    congrArg (ν j) ((h.isFibreIso.division h0).apply_symm_apply η)⟩

end NumbersFibres

variable [Finite ι] {C : StableNodalCurve g (n + 3 * d)} {v : ι → f.Obstruction}
  {μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))}

/-- **Every marked domain** of `f` is `f`'s own domain with numbered fibres, up to isomorphism. -/
theorem IsFibreVector.exists_vector (hq : Injective q) (hμ : IsFibreVector v q z₀ μ) :
    ∃ x, ∃ h : f.NumbersFibres q x, CurveBundle.Total.mk (V := fibreBundle ι g n d) μ =
      .mk (V := fibreBundle ι g n d) (h.vector hμ.1 v) := by
  obtain ⟨h0, e, he, h1⟩ := id hμ
  have h : f.NumbersFibres q fun k => e.toEquiv (C.mark (Fin.natAdd n k)) := by
    refine ⟨hq, e.toEquiv.injective.comp (C.injective_mark.comp (Fin.natAdd_injective _ _)),
      fun k hk => ?_, he.fibre⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact disjoint_left.1 ((isFibreCurve_iff.2 ⟨e, he⟩).isRegularValue i).2
      ((he.fibre i).superset ⟨j, rfl⟩) hk
  refine ⟨_, h, CurveBundle.Total.mk_eq_mk_iff.2 ⟨e, ⟨he.nodePairs, ?_⟩, ?_⟩⟩
  · refine Fin.addCases (fun i => ?_) fun k => ?_
    · rw [h.mark_castAdd, he.mark]
    · rw [h.mark_natAdd]
  · exact funext fun i => LinearMap.ext fun η => h1 i ((h.isFibreIso.division h0).symm η) _
      (congrArg (pullForm e.toEquiv) ((h.coe_division h0 _).symm.trans
        (congrArg Subtype.val ((h.isFibreIso.division h0).apply_symm_apply η)))).symm

/-- A renumbering of the fibres. -/
theorem IsFibreVector.exists_smul (hμ : IsFibreVector v q z₀ μ) (σ : renumberings n d) :
    ∃ (C' : StableNodalCurve g (n + 3 * d))
      (μ' : ι → Module.Dual ℂ (poleForms C'.node (C'.mark '' zeroMarks n d))),
      IsFibreVector v q z₀ μ' ∧
        σ • (.mk (V := fibreBundle ι g n d) μ : (fibreBundle ι g n d).Total) =
          .mk (V := fibreBundle ι g n d) μ' := by
  obtain ⟨h0, e, he, h1⟩ := hμ
  refine ⟨relabelMarks σ.1 C, _, (he.relabel σ).exists_isFibreVector h0 v,
    (smul_mk_eq_mk_iff σ).2 ⟨biholRefl _, isNodalIso_refl _, fun i θ η hθ => ?_⟩⟩
  exact h1 i (((he.relabel σ).division h0).symm η) θ ((hθ.trans (pullForm_id η.2.1)).trans
    (congrArg Subtype.val (((he.relabel σ).division h0).apply_symm_apply η)).symm)

end GromovWitten.FixedMaps.StableMap
