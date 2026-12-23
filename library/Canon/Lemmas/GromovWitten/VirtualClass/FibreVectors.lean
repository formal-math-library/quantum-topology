/-
Families of vectors of `H¹(C, f^* O(-1))`, read on domains marked by fibres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreNumbering
import Canon.Lemmas.GromovWitten.VirtualClass.FibreTopology

/-!
# Vectors on marked domains

A family of vectors of the spaces `H¹(C, f^* O(-1))` is read, on the domain of the stable map `f`
marked by the fibres over three points `q i`, as a family of linear forms on the differentials with
simple poles over `q 0`.  These linear forms determine the family of vectors, and the fibres of this
map of total spaces are the orbits of the renumberings.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.ofFibreVector`: the map of total spaces.

## Main results

* `GromovWitten.FixedMaps.StableMap.ofFibreVector_eq`,
  `GromovWitten.FixedMaps.StableMap.ofFibreVector_eq_iff`,
  `GromovWitten.FixedMaps.StableMap.isOpenMap_ofFibreVector`.
* `GromovWitten.FixedMaps.StableMap.ObstructionBundle.continuous_proj`.
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

/-- The quotient of a pull-back by `z - z₀` is the pull-back of the quotient. -/
theorem divideForm_pullForm {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : X → OnePoint ℂ} {ψ : Y → OnePoint ℂ} {i : X → Y}
    (h : ∀ x, ψ (i x) = φ x) (z₀ : ℂ) (θ : Bool → atlas ℂ Y → ℂ → ℂ) :
    divideForm φ z₀ (fun b => pullForm i (θ b)) = pullForm i (divideForm ψ z₀ θ) := by
  funext e z
  change (φ (e.1.symm z)).elim (pullForm i (θ true) e z)
    (fun c => pullForm i (θ false) e z / (c - z₀)) = _
  by_cases hz : z ∈ e.1.target
  · have h1 : (chartAt ℂ (i (e.1.symm z))).symm (chartAt ℂ (i (e.1.symm z)) (i (e.1.symm z))) =
        i (e.1.symm z) := (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
    simp only [pullForm_apply, indicator_of_mem hz, tensorAlong, comp_apply]
    change _ = (ψ ((chartAt ℂ _).symm _)).elim _ (fun c => _ / (c - z₀)) * _
    rw [h1, h]
    cases φ (e.1.symm z) using OnePoint.rec
    exacts [rfl, mul_div_right_comm _ _ _]
  · simp only [pullForm_apply, indicator_of_notMem hz]
    cases φ (e.1.symm z) using OnePoint.rec
    exacts [rfl, zero_div _]

namespace StableMap

variable {ι : Type} {g n d : ℕ} {f f' : StableMap g n d} {C D : StableNodalCurve g (n + 3 * d)}
  {q : Fin 3 → OnePoint ℂ} {z₀ : ℂ} {v : ι → f.Obstruction} {v' : ι → f'.Obstruction}
  {μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))}
  {ν : ι → Module.Dual ℂ (poleForms D.node (D.mark '' zeroMarks n d))}

/-- The domain of a map, marked by fibres, is also that of each isomorphic map. -/
theorem IsFibreIso.trans {e : Biholomorph C.carrier f.curve.carrier} (he : f.IsFibreIso C q e)
    {E : Biholomorph f.curve.carrier f'.curve.carrier} (hE : f.IsIso f' E) :
    f'.IsFibreIso C q (biholTrans e E) := by
  refine ⟨?_, fun i => (congrArg E.toEquiv (he.mark i)).trans (hE.2.1 i), fun i => ?_⟩
  · rw [← hE.1, ← he.nodePairs, ← image_comp]
    exact congrArg (· '' _) (funext fun w => by
      rw [comp_apply, Sym2.map_map]
      rfl)
  · rw [show f'.toFun = f.toFun ∘ E.toEquiv.symm from funext fun x => by
      rw [comp_apply, ← hE.2.2, Equiv.apply_symm_apply], preimage_comp, he.fibre,
      ← Equiv.image_eq_preimage_symm, ← range_comp]
    rfl

/-- The quotient of a differential by `z - q 0` is a differential. -/
theorem IsFibreIso.divideForm_mem {e : Biholomorph C.carrier f.curve.carrier}
    (he : f.IsFibreIso C q e) (h0 : q 0 = z₀) (θ : lineForms f.curve.node f.toFun 1) :
    divideForm f.toFun z₀ θ ∈ poleForms f.curve.node (f.toFun ⁻¹' {(z₀ : OnePoint ℂ)}) :=
  (isUnramifiedOver he.nodePairs (he.fibre_zero h0)
    ((ncard_coe_finset _).trans card_zeroMarks)).divideForm_mem θ.2

/-- Linear forms on the domain of a stable map, marked by fibres, are a family of vectors. -/
theorem IsFibreIso.isFibreVector {e : Biholomorph C.carrier f.curve.carrier}
    (he : f.IsFibreIso C q e) (h0 : q 0 = z₀)
    (μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))) :
    IsFibreVector (fun i => (he.division h0).dualMap (μ i)) q z₀ μ :=
  ⟨h0, e, he, fun i _ _ hη => congrArg (μ i) (Subtype.ext hη)⟩

/-- Isomorphic families of vectors are read in the same way on the domains marked by fibres. -/
theorem IsFibreVector.of_isIso (h : IsFibreVector v q z₀ μ)
    {E : Biholomorph f.curve.carrier f'.curve.carrier} (hE : f.IsIso f' E)
    (hv : ∀ i θ, v i (hE.pullForms 1 θ) = v' i θ) : IsFibreVector v' q z₀ μ := by
  obtain ⟨h0, e, he, h1⟩ := h
  refine ⟨h0, _, he.trans hE, fun i θ η hη => (h1 i _ η ?_).trans (hv i θ)⟩
  rw [hη]
  refine (pullForm_comp (i := E.toEquiv) e.mdifferentiable_toFun E.mdifferentiable_toFun
    ((he.trans hE).divideForm_mem h0 θ).1).trans ?_
  exact congrArg (pullForm e.toEquiv) (divideForm_pullForm hE.2.2 z₀ _).symm

/-- Two numberings of the fibres differ by a renumbering. -/
theorem IsFibreIso.exists_renumbering {e : Biholomorph C.carrier f.curve.carrier}
    (he : f.IsFibreIso C q e) {e' : Biholomorph D.carrier f.curve.carrier}
    (he' : f.IsFibreIso D q e') : ∃ σ : renumberings n d,
      IsNodalIso (relabelMarks σ.1 C) D (biholTrans e (biholSymm e')) := by
  let E := biholTrans e' (biholSymm e)
  have hE : ∀ x, e.toEquiv (E.toEquiv x) = e'.toEquiv x := fun x => e.toEquiv.apply_symm_apply _
  obtain ⟨σ, hσ, h⟩ := exists_renumbersFibres (E := E.toEquiv)
    (fun i => e.toEquiv.injective ((hE _).trans ((he'.mark i).trans (he.mark i).symm))) fun i => by
    refine e.toEquiv.injective.image_injective ?_
    rw [← range_comp, ← range_comp]
    exact (congrArg range (funext fun j => hE _)).trans ((he'.fibre i).symm.trans (he.fibre i))
  refine ⟨⟨σ, hσ⟩⁻¹, (Sym2.map.injective e'.toEquiv.injective).image_injective ?_, fun k => ?_⟩
  · rw [he'.nodePairs, ← he.nodePairs, ← image_comp]
    refine congrArg (· '' _) (funext fun z => ?_)
    rw [comp_apply, Sym2.map_map]
    exact congrArg (Sym2.map · z) (funext fun x => e'.toEquiv.apply_symm_apply _)
  · refine (e'.toEquiv.symm_apply_eq.2 ?_).symm
    exact (congrArg e.toEquiv (h k).symm).trans (hE _)

/-- A renumbering of the fibres of a marked domain. -/
theorem IsFibreIso.relabel {e : Biholomorph C.carrier f.curve.carrier} (he : f.IsFibreIso C q e)
    (σ : renumberings n d) : f.IsFibreIso (relabelMarks σ.1 C) q e := by
  refine ⟨he.nodePairs, fun i => ?_, fun i => ?_⟩
  · rw [← he.mark]
    exact congrArg (fun k => e.toEquiv (C.mark k)) (σ⁻¹.2.1 i)
  · rw [he.fibre]
    refine (range_comp (fun k => e.toEquiv (C.mark k)) _).trans ?_
    rw [← σ⁻¹.2.2 i, ← range_comp]
    rfl

variable [Finite ι]

/-- **The families of vectors that are read as given linear forms** on marked domains are isomorphic
exactly when the linear forms have the same class, up to a renumbering. -/
theorem IsFibreVector.mk_eq_mk_iff (hq : Injective q) (hd : 0 < d) (h : IsFibreVector v q z₀ μ)
    (h' : IsFibreVector v' q z₀ ν) : ObstructionBundle.mk v = ObstructionBundle.mk v' ↔
      ∃ σ : renumberings n d, σ • (.mk (V := fibreBundle ι g n d) μ : (fibreBundle ι g n d).Total) =
        .mk (V := fibreBundle ι g n d) ν := by
  refine ⟨fun hv => ?_, fun ⟨σ, hσ⟩ => ?_⟩
  · obtain ⟨E, hE, hv⟩ := Quotient.exact hv
    obtain ⟨h0, e, he, h1⟩ := h.of_isIso hE hv
    obtain ⟨-, e', he', h1'⟩ := h'
    obtain ⟨σ, hσ⟩ := he.exists_renumbering he'
    refine ⟨σ, (smul_mk_eq_mk_iff σ).2 ⟨_, hσ, fun i θ η hθ => ?_⟩⟩
    obtain ⟨ω, rfl⟩ := (he'.division h0).surjective η
    refine (h1 i ω θ (hθ.trans ?_)).trans (h1' i ω _ rfl).symm
    refine (pullForm_comp (i := e'.toEquiv) (biholTrans e (biholSymm e')).mdifferentiable_toFun
      e'.mdifferentiable_toFun (he'.divideForm_mem h0 ω).1).symm.trans ?_
    exact congrArg (pullForm · _) (funext fun x => e'.toEquiv.apply_symm_apply _)
  · obtain ⟨ε, hε, hμ⟩ := (smul_mk_eq_mk_iff σ).1 hσ
    obtain ⟨h0, e, he, h1⟩ := h
    obtain ⟨-, e', he', h1'⟩ := h'
    have heσ := he.relabel σ
    have h2 := (isFibreMap_comp (C := relabelMarks σ.1 C) heσ.nodePairs heσ.fibre).eq hq hd
      ((isFibreMap_comp he'.nodePairs he'.fibre).comp hε)
    have hE : f.IsIso f' (biholTrans (biholSymm e) (biholTrans ε e')) := by
      refine ⟨?_, fun i => ?_, fun x => ?_⟩
      · rw [← he'.nodePairs, ← hε.1, ← he.nodePairs, ← image_comp, ← image_comp]
        refine congrArg (· '' _) (funext fun z => ?_)
        rw [comp_apply, comp_apply, Sym2.map_map, Sym2.map_map]
        exact congrArg (Sym2.map · z) (funext fun x =>
          congrArg (fun y => e'.toEquiv (ε.toEquiv y)) (e.toEquiv.symm_apply_apply x))
      · rw [← heσ.mark, ← he'.mark, hε.2]
        exact congrArg (fun y => e'.toEquiv (ε.toEquiv y)) (e.toEquiv.symm_apply_apply _)
      · exact (congrFun h2 (e.toEquiv.symm x)).symm.trans
          (congrArg f.toFun (e.toEquiv.apply_symm_apply x))
    refine Quotient.sound ⟨_, hE, fun i ω => ?_⟩
    refine (h1 i _ (he.division h0 (hE.pullForms 1 ω)) rfl).symm.trans
      ((hμ i _ (he'.division h0 ω) ?_).trans (h1' i ω _ rfl))
    have h3 := (he'.divideForm_mem h0 ω).1
    refine Eq.trans (congrArg (pullForm e.toEquiv) (divideForm_pullForm hE.2.2 z₀ ω)) ?_
    refine (pullForm_comp (i := (biholTrans (biholSymm e) (biholTrans ε e')).toEquiv)
      e.mdifferentiable_toFun (biholTrans _ _).mdifferentiable_toFun h3).symm.trans (.trans ?_
        (pullForm_comp (i := e'.toEquiv) ε.mdifferentiable_toFun e'.mdifferentiable_toFun h3))
    exact congrArg (pullForm · _) (funext fun x =>
      congrArg (fun y => e'.toEquiv (ε.toEquiv y)) (e.toEquiv.symm_apply_apply x))

variable (ι g n d q) in
/-- The classes of families of linear forms on the domains of stable maps, marked by the fibres over
the points `q i`. -/
def fibreVectors : Set (fibreBundle ι g n d).Total :=
  CurveBundle.Total.proj ⁻¹' fibreClasses g n d q

/-- Linear forms on the domain of a stable map are a family of vectors. -/
theorem exists_isFibreVector_total (h0 : q 0 = z₀) (x : fibreVectors ι g n d q) :
    ∃ (y : ObstructionBundle ι g n d) (f : StableMap g n d) (v : ι → f.Obstruction)
      (C : StableNodalCurve g (n + 3 * d))
      (μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))),
      .mk v = y ∧ IsFibreVector v q z₀ μ ∧ .mk (V := fibreBundle ι g n d) μ = x.1 := by
  obtain ⟨x, f, C, hC, hx⟩ := x
  obtain ⟨D, μ, rfl⟩ := CurveBundle.Total.exists_mk x
  obtain ⟨e, he⟩ := isFibreCurve_iff.1 (hC.of_mk_eq hx.symm)
  exact ⟨_, f, _, D, μ, rfl, he.isFibreVector h0 μ, rfl⟩

/-- The family of vectors that is read as a given family of linear forms. -/
def ofFibreVector (h0 : q 0 = z₀) (x : fibreVectors ι g n d q) : ObstructionBundle ι g n d :=
  (exists_isFibreVector_total h0 x).choose

/-- **The linear forms on a marked domain determine the family of vectors.** -/
theorem ofFibreVector_eq (hq : Injective q) (hd : 0 < d) (h : IsFibreVector v q z₀ μ)
    {x : fibreVectors ι g n d q} (hx : .mk (V := fibreBundle ι g n d) μ = x.1) :
    ofFibreVector h.1 x = .mk v := by
  obtain ⟨f', v', D, ν, h1, h2, h3⟩ := (exists_isFibreVector_total h.1 x).choose_spec
  exact h1.symm.trans ((h2.mk_eq_mk_iff hq hd h).2 ⟨1, by rw [one_smul, h3, hx]⟩)

/-- The map lies over that of the classes of marked domains. -/
theorem proj_ofFibreVector (hq : Injective q) (hd : 0 < d) (h0 : q 0 = z₀)
    (x : fibreVectors ι g n d q) :
    (ofFibreVector h0 x).proj = ofFibreClass q ⟨x.1.proj, x.2⟩ := by
  obtain ⟨f, v, C, μ, h1, h2, h3⟩ := (exists_isFibreVector_total h0 x).choose_spec
  obtain ⟨-, e, he, -⟩ := h2
  refine (congrArg ObstructionBundle.proj h1.symm).trans ?_
  exact (ofFibreClass_eq (c := ⟨x.1.proj, x.2⟩) hq hd (isFibreCurve_iff.2 ⟨e, he⟩)
    (congrArg CurveBundle.Total.proj h3)).symm

/-- **The renumberings are the fibres of the map.** -/
theorem ofFibreVector_eq_iff (hq : Injective q) (hd : 0 < d) (h0 : q 0 = z₀)
    {x y : fibreVectors ι g n d q} :
    ofFibreVector h0 x = ofFibreVector h0 y ↔ ∃ σ : renumberings n d, σ • x.1 = y.1 := by
  obtain ⟨f, v, C, μ, h1, h2, h3⟩ := (exists_isFibreVector_total h0 x).choose_spec
  obtain ⟨f', v', D, ν, h1', h2', h3'⟩ := (exists_isFibreVector_total h0 y).choose_spec
  rw [← h3, ← h3', ← h2.mk_eq_mk_iff hq hd h2', h1, h1']
  rfl

/-- **Every family of vectors** over the given classes is read on a marked domain. -/
theorem exists_ofFibreVector_eq (hq : Injective q) (hd : 0 < d) (h0 : q 0 = z₀)
    {x : ObstructionBundle ι g n d} (hx : x.proj ∈ range (ofFibreClass q)) :
    ∃ y, ofFibreVector h0 y = x := by
  obtain ⟨c, hc⟩ := hx
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨f', C, hC, hcC⟩ := c.2
  have hC' := hC.of_toModuli_eq ((ofFibreClass_eq hq hd hC hcC).symm.trans hc)
  obtain ⟨e, he⟩ := isFibreCurve_iff.1 hC'
  exact ⟨⟨_, f, C, hC', rfl⟩, ofFibreVector_eq hq hd (he.exists_isFibreVector h0 v) rfl⟩

/-- The map to the families of vectors is open. -/
theorem isOpenMap_ofFibreVector (hq : Injective q) (hd : 0 < d) (h0 : q 0 = z₀) :
    IsOpenMap (ofFibreVector (ι := ι) (g := g) (n := n) (d := d) h0) := by
  rintro _ ⟨O, hO, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, z₀, O, hq, hO, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨f, v, C, μ, h1, h2, h3⟩ := (exists_isFibreVector_total h0 y).choose_spec
    exact ⟨f, v, C, μ, h1, h2, h3 ▸ hy⟩
  · rintro ⟨f, v, C, μ, rfl, h, hμ⟩
    obtain ⟨-, e, he, -⟩ := id h
    exact ⟨⟨_, f, C, isFibreCurve_iff.2 ⟨e, he⟩, rfl⟩, hμ, ofFibreVector_eq hq hd h rfl⟩

/-- Every family of vectors is read on a domain marked by fibres. -/
theorem exists_exists_ofFibreVector_eq (hd : 0 < d) (x : ObstructionBundle ι g n d) :
    ∃ (q : Fin 3 → OnePoint ℂ) (z₀ : ℂ) (h0 : q 0 = z₀), Injective q ∧
      x ∈ range (ofFibreVector (ι := ι) (g := g) (n := n) (d := d) h0) := by
  obtain ⟨⟨f, v⟩, rfl⟩ := Quotient.exists_rep x
  let u := (f.finite_not_isRegularValue.union (finite_singleton OnePoint.infty)).infinite_compl
    |>.natEmbedding
  have hu i : f.IsRegularValue (u i) ∧ (u i : OnePoint ℂ) ≠ OnePoint.infty := by
    simpa [and_comm] using (u i).2
  obtain ⟨z₀, h0⟩ := OnePoint.ne_infty_iff_exists.1 (hu 0).2
  have hq : Injective fun i : Fin 3 => (u i : OnePoint ℂ) := fun i j h =>
    Fin.val_injective (u.injective (Subtype.val_injective h))
  obtain ⟨C, hC⟩ := f.exists_isFibreCurve hd hq fun i => (hu i).1
  exact ⟨_, z₀, h0.symm, hq, exists_ofFibreVector_eq hq hd h0.symm
    ⟨⟨_, f, C, hC, rfl⟩, ofFibreClass_eq hq hd hC rfl⟩⟩

/-- The projection to the space of stable maps is continuous. -/
theorem ObstructionBundle.continuous_proj (hd : 0 < d) :
    Continuous (ObstructionBundle.proj : ObstructionBundle ι g n d → Moduli g n d) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨q, z₀, h0, hq, y, rfl⟩ := exists_exists_ofFibreVector_eq hd x
  refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) ((isOpenMap_ofFibreVector hq hd h0).nhds_le y)
  have h1 : Continuous fun y : fibreVectors ι g n d q =>
      ofFibreClass q ⟨y.1.proj, y.2⟩ := (continuous_ofFibreClass hq hd).comp
    (((fibreBundle ι g n d).continuous_proj.comp continuous_subtype_val).subtype_mk _)
  exact (h1.congr fun y => (proj_ofFibreVector hq hd h0 y).symm).continuousAt

end StableMap

end GromovWitten.FixedMaps
