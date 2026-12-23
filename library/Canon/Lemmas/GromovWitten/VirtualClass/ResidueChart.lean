/-
The stable maps to the sphere without branch point at infinity as zeros of residues.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPointLimit
import Canon.Lemmas.GromovWitten.VirtualClass.BranchRegion
import Canon.Lemmas.GromovWitten.VirtualClass.CompactSpace
import Canon.Lemmas.GromovWitten.VirtualClass.Hausdorff
import Canon.Lemmas.GromovWitten.VirtualClass.ResidueVector
import Canon.Lemmas.GromovWitten.VirtualClass.ResidueVectorLimit
import Canon.Lemmas.GromovWitten.VirtualClass.VertexCompact

/-!
# Stable maps as zeros of residues

A stable map of genus `g` and degree `d` to the sphere without branch point at `∞` has `d` simple
poles.  It is a function on a stable curve with `d` marked points, joined with spheres where the
residue is zero.  So it is given by the residues at the marked points and a constant, and these are
the zeros of an equivariant map to the dual of the Hodge bundle.  This leaves out genus `0` with
`d ≤ 2`, where there are no stable curves with `d` marked points.

## Main definitions

* `GromovWitten.residueChart`: the chart whose vectors are residues and a constant.

## Main results

* `GromovWitten.exists_isQuotientMap_residueChart`: the stable maps without branch point at `∞` are
  the zeros of the residues, up to the numbering of the poles.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten

open FixedMaps

/-- The total space of a curve bundle is a Hausdorff space. -/
theorem CurveBundle.t2Space_total {g n : ℕ} (hg : 2 < 2 * g + n) {ι : Type} [Finite ι]
    {w : ι → ℕ} (V : CurveBundle g n w) (hw : ∀ i, 0 < w i) : T2Space V.Total := by
  have := t2Space g n
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have : T2Space (V.reindex e.symm).Total :=
    ((V.reindex e.symm).orbibundle (fun _ => hw _) hg).t2Space
  exact (V.reindexHomeomorph e.symm).symm.t2Space

section Chart

variable {g d r N : ℕ} {z : ∀ C : StableNodalCurve g d, Fin d → C.carrier → ℂ}

/-- The **chart of residues**: its vectors are a tangent vector at each of the `d` marked points and
a constant. -/
def residueChart (hg : 2 < 2 * g + d) (hz : IsMarkCoordinates (N + 1) z) (hN : 1 ≤ N)
    (hr : r + 2 = 2 * g + 2 * d) : VertexChart g d 1 r :=
  stableVertex (μ := fun _ => 1) (k := fun _ => 1) hg hz (fun _ => hN) (fun _ => one_pos) one_pos
    (fun _ => rfl) (by simp; omega)

variable (hg : 2 < 2 * g + d) (hz : IsMarkCoordinates (N + 1) z) (hN : 1 ≤ N)
  (hr : r + 2 = 2 * g + 2 * d)

/-- The tangent vectors of a vector of the chart. -/
def residueTangents : C((residueChart hg hz hN hr).bundle.Total,
    (CurveBundle.pi (tangentBundle (g := g) (n := d))).Total) where
  toFun := CurveBundle.Total.map (fun _ v k => (v.1 k).1) fun _ _ _ _ _ => rfl
  continuous_toFun := CurveBundle.Total.continuous_of_tendsToVector fun H hx =>
    CurveBundle.TendsToVector.tendsto_mk H ((CurveBundle.tendsToVector_pi_iff H).2 fun k =>
      ((tendsToVector_polarBundle_iff H).1 ((CurveBundle.tendsToVector_sum_iff H).1 hx).1 k).1)

variable {hg hz hN hr} in
/-- Equal vectors have the same stable map. -/
theorem toModuli_eq_of_residueVector_eq {C C' : StableNodalCurve g d}
    {v : (residueChart hg hz hN hr).bundle.fibre C}
    {v' : (residueChart hg hz hN hr).bundle.fibre C'}
    (hv : CurveBundle.Total.mk v = .mk v') {P P' : PolarMap fun _ : Fin d => 1} (hP : P.IsStable g)
    (hP' : P'.IsStable g) (h : IsPolarMapOf C (z C) v.1 (v.2 ()) P)
    (h' : IsPolarMapOf C' (z C') v'.1 (v'.2 ()) P') :
    (P.toStableMap hP).toModuli = (P'.toStableMap hP').toModuli := by
  obtain ⟨φ, hφ, rfl⟩ := CurveBundle.Total.mk_eq_mk_iff.1 hv
  obtain ⟨e, he⟩ := h.exists_isIso (k := fun _ => 1) hg hz (fun _ => hN) (fun _ => one_pos) h'
    (CurveBundle.Total.mk_eq_mk_iff.2 ⟨φ, hφ, rfl⟩)
  exact StableMap.toModuli_eq_iff.2 ⟨e, he.1, fun k => k.elim0, he.2.2⟩

variable {hg hz hN hr} in
/-- The vectors with residues zero are those of the stable polar maps. -/
theorem mk_mem_zeros_residueChart {C : StableNodalCurve g d}
    {v : (residueChart hg hz hN hr).bundle.fibre C} : .mk v ∈ (residueChart hg hz hN hr).zeros ↔
      ∃ P : PolarMap fun _ : Fin d => 1, P.IsStable g ∧ IsPolarMapOf C (z C) v.1 (v.2 ()) P := by
  refine (mem_zeros_stableVertex hg hz (fun _ => hN) (fun _ => one_pos) one_pos (fun _ => rfl) _
    v).trans ⟨fun h => exists_isPolarMapOf hz (fun _ => one_pos) h.exists,
      fun ⟨P, hP, f, _, _, _, hf, _⟩ => ?_⟩
  exact existsUnique_isVertexFunction hg (fun _ => one_pos) (hz.order_mark C)
    ⟨f, hf.isPolarFunction⟩ _

/-- **The stable maps without branch point at `∞`** are the vectors with residues zero, up to the
numbering of the poles. -/
theorem exists_isQuotientMap_residueChart (hd : 0 < d) :
    ∃ G : (residueChart hg hz hN hr).zeros → {m : StableMap.Moduli g 0 d // ∞ ∉ m.branchPoints},
      IsQuotientMap G ∧
      (∀ {C} (v : (residueChart hg hz hN hr).bundle.fibre C) hv {P} (hP : P.IsStable g),
        IsPolarMapOf C (z C) v.1 (v.2 ()) P → (G ⟨.mk v, hv⟩).1 = (P.toStableMap hP).toModuli) ∧
      ∀ {C} (v : (residueChart hg hz hN hr).bundle.fibre C) hv y, G ⟨.mk v, hv⟩ = G y ↔
        ∃ σ, y.1 = .mk (C := relabelMarks σ C) (relabelPolar (σ := σ) (fun _ => rfl) v.1, v.2) := by
  have key (x : (residueChart hg hz hN hr).zeros) : ∃ (C : StableNodalCurve g d)
      (v : (residueChart hg hz hN hr).bundle.fibre C) (P : PolarMap fun _ : Fin d => 1),
        x.1 = .mk v ∧ P.IsStable g ∧ IsPolarMapOf C (z C) v.1 (v.2 ()) P := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨C, v, rfl⟩ := x.exists_mk
    obtain ⟨P, hP, h⟩ := mk_mem_zeros_residueChart.1 hx
    exact ⟨C, v, P, rfl, hP, h⟩
  choose C v P hv hP h using key
  let G (x : (residueChart hg hz hN hr).zeros) :
      {m : StableMap.Moduli g 0 d // ∞ ∉ m.branchPoints} :=
    ⟨((P x).toStableMap (hP x)).toModuli, (P x).infty_notMem_branchPoints⟩
  have hG {C' : StableNodalCurve g d} (v' : (residueChart hg hz hN hr).bundle.fibre C') (hv')
      {P' : PolarMap fun _ : Fin d => 1} (hP' : P'.IsStable g)
      (h' : IsPolarMapOf C' (z C') v'.1 (v'.2 ()) P') :
      (G ⟨.mk v', hv'⟩).1 = (P'.toStableMap hP').toModuli :=
    toModuli_eq_of_residueVector_eq (hv ⟨.mk v', hv'⟩).symm (hP _) hP' (h _) h'
  have hsurj : Surjective G := by
    rintro ⟨m, hm⟩
    obtain ⟨F, rfl⟩ := Quotient.exists_rep m
    have hF := (F.isRegularValue_of_notMem_branchPoints hm).1
    have := (finite_of_ncard_ne_zero (hF.trans_ne hd.ne')).to_subtype
    let ε := (Finite.equivFinOfCardEq hF).symm
    obtain ⟨P, hP, e, he, -⟩ := F.exists_polarMap hm (Subtype.val_injective.comp ε.injective)
      (by rw [range_comp, ε.surjective.range_eq, image_univ, Subtype.range_coe])
    obtain ⟨C, x, c, h⟩ := hP.exists_isPolarMapOf hg hz
    exact ⟨⟨.mk (C := C) (x, fun _ => c), mk_mem_zeros_residueChart.2 ⟨P, hP, h⟩⟩,
      Subtype.ext ((hG _ _ hP h).trans (StableMap.toModuli_eq_iff.2 ⟨e, he⟩))⟩
  have hB (x : (residueChart hg hz hN hr).zeros) :
      (G x).1.branchPoints = ((residueChart hg hz hN hr).branch x.1).map (↑) := by
    rw [hv x]
    exact (h x).branchPoints_eq hz
  have := StableMap.compactSpace_stableMaps (g := g) (n := 0) hd
  have := StableMap.t2Space_stableMaps (g := g) (n := 0) hd
  have hcont : Continuous G := by
    refine continuous_iff_ultrafilter.2 fun x₀ U hU => tendsto_subtype_rng.2 ?_
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, Tendsto (fun x => (G x).1) U (𝓝 m₀) :=
      ⟨_, (U.map fun x => (G x).1).le_nhds_lim⟩
    have hm : m₀.branchPoints = ((residueChart hg hz hN hr).branch x₀.1).map (↑) :=
      StableMap.Moduli.branchPoints_eq_of_tendsto hd hm₀ (.of_forall hB)
        (by rw [(residueChart hg hz hN hr).card_branch _ x₀.2, hr]) fun l =>
          ((continuousOn_iff_continuous_domRestrict.1
            ((residueChart hg hz hN hr).continuousOn_powerSum l)).tendsto x₀).mono_left hU
    have hinf : ∞ ∉ m₀.branchPoints := by simp [hm]
    have h' := h
    choose f t i j hf hj using h'
    obtain ⟨P₀, hP₀, rfl, h₀⟩ := IsPolarJoin.exists_tendsto_residues hg hd hm₀ hinf hj fun x k =>
      (hj x).isRootVector hz (fun _ => one_pos) (hf x).isPolarFunction k
    obtain ⟨C₀, x', c, h'⟩ := hP₀.exists_isPolarMapOf hg hz
    have hc : c = (v x₀).2 () := h'.const_eq hg hz (h x₀) (hm.trans (hB x₀).symm)
    obtain ⟨f₀, t₀, i₀, j₀, hf₀, hj₀⟩ := id h'
    have h1 := h₀ hj₀ fun k => hj₀.isRootVector hz (fun _ => one_pos) hf₀.isPolarFunction k
    have := CurveBundle.t2Space_total hg (.pi (tangentBundle (g := g) (n := d))) fun _ => one_pos
    have h2 : residueTangents hg hz hN hr x₀.1 = .mk (C := C₀) fun k => (x' k).1 :=
      tendsto_nhds_unique ((((residueTangents hg hz hN hr).continuous.comp
        continuous_subtype_val).tendsto x₀).mono_left hU) (h1.congr fun x => by
          rw [comp_apply, hv x]
          rfl)
    rw [hv x₀] at h2
    obtain ⟨φ, hφ, h3⟩ := CurveBundle.Total.mk_eq_mk_iff.1 h2
    have h4 : CurveBundle.Total.mk (V := (residueChart hg hz hN hr).bundle) (v x₀) =
        .mk (C := C₀) (x', fun _ => c) := CurveBundle.Total.mk_eq_mk_iff.2 ⟨φ, hφ, Prod.ext
      (funext fun k => Prod.ext (congrFun h3 k) (funext fun j => Fin.elim0 j))
        (funext fun _ => hc.symm)⟩
    have h5 : (G x₀).1 = _ := toModuli_eq_of_residueVector_eq h4 (hP x₀) hP₀ (h x₀) h'
    rwa [h5]
  have hproper : IsProperMap G := by
    have : LocallyCompactSpace {m : StableMap.Moduli g 0 d // ∞ ∉ m.branchPoints} :=
      (StableMap.Moduli.isOpen_setOf_notMem_branchPoints hd ∞).locallyCompactSpace
    refine isProperMap_iff_isCompact_preimage.2 ⟨hcont, fun K hK => ?_⟩
    obtain ⟨R, hR⟩ := StableMap.Moduli.exists_norm_le_of_isCompact hd
      (hK.image continuous_subtype_val) (by rintro _ ⟨m, -, rfl⟩; exact m.2)
    obtain ⟨K', hK', hKc, hKb⟩ := (residueChart hg hz hN hr).exists_isCompact one_pos R
    refine (IsInducing.subtypeVal.isCompact_preimage_iff (by rwa [Subtype.range_coe])).2 hKc
      |>.of_isClosed_subset (hK.isClosed.preimage hcont) fun x hx => hKb _ x.2 fun b hb => ?_
    obtain ⟨w, hw, hwR⟩ := hR (G x).1 ⟨_, hx, rfl⟩ b (by
      rw [hB]
      exact Multiset.mem_map_of_mem _ hb)
    rwa [OnePoint.coe_injective hw]
  refine ⟨G, hproper.isClosedMap.isQuotientMap hcont hsurj, hG, fun v hv y => ?_⟩
  obtain ⟨P₁, hP₁, h₁⟩ := mk_mem_zeros_residueChart.1 hv
  obtain ⟨y, hy⟩ := y
  obtain ⟨C', v', rfl⟩ := y.exists_mk
  obtain ⟨P₂, hP₂, h₂⟩ := mk_mem_zeros_residueChart.1 hy
  rw [Subtype.ext_iff, hG v hv hP₁ h₁, hG v' hy hP₂ h₂]
  constructor
  · intro he
    obtain ⟨e, he⟩ := StableMap.toModuli_eq_iff.1 he
    have hm (k) : ∃ l, P₂.curve.mark l = e.toEquiv (P₁.curve.mark k) :=
      (P₂.toFun_eq_infty_iff _).1 ((he.2.2 _).trans ((P₁.toFun_eq_infty_iff _).2 ⟨k, rfl⟩))
    choose s hs using hm
    have hsi : Injective s := fun k l h =>
      P₁.curve.injective_mark (e.toEquiv.injective (by rw [← hs, ← hs, h]))
    let σ := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hsi)
    exact ⟨σ, h₁.mk_eq hg hz h₂ (σ := σ) (e := e) ⟨he.1, fun k =>
      (hs (σ.symm k)).symm.trans (congrArg P₂.curve.mark (σ.apply_symm_apply k)), he.2.2⟩⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨C'', x, c, h⟩ := (hP₁.renumber σ).exists_isPolarMapOf hg hz
    have h3 := h₁.mk_eq hg hz h (σ := σ) (e := biholRefl _) (m := fun _ => 1) (l := 1)
      ⟨by simp [biholRefl], fun _ => rfl, fun _ => rfl⟩
    exact toModuli_eq_of_residueVector_eq (h3.trans hσ.symm) (hP₁.renumber σ) hP₂ h h₂

end Chart

end GromovWitten
