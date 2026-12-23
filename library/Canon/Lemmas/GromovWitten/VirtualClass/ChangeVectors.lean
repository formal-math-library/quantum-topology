/-
Nearby families of vectors of `H¹(C, f^* O(-1))`, over all triples of points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.AddFibres
import Canon.Lemmas.GromovWitten.VirtualClass.ConvergingMaps
import Canon.Lemmas.GromovWitten.VirtualClass.DivisionLimit
import Canon.Lemmas.GromovWitten.VirtualClass.FibreCurveVector

/-!
# Nearby vectors over other points

When families of vectors of the spaces `H¹(C, f^* O(-1))`, read on domains marked by the fibres over
three points, are near each other, they are so over any three points.  For the domains converge by
maps that carry fibres to fibres, and differentials that converge when divided by `z - z₁` converge
when divided by `z - z₀`.  So the map from the linear forms on marked domains to the families of
vectors is continuous.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.FollowsVectors`

## Main results

* `GromovWitten.FixedMaps.StableMap.followsVectors`
* `GromovWitten.FixedMaps.StableMap.continuous_ofFibreVector`
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {ι : Type} {g n d : ℕ} {f : StableMap g n d} {q q' : Fin 3 → OnePoint ℂ} {z₀ z₁ : ℂ}
  {x y : Fin (3 * d) → f.curve.carrier}

section

variable {F : ℕ → StableMap g n d} {X Y : ∀ k, Fin (3 * d) → (F k).curve.carrier}
  {p : ℕ → Fin 3 → OnePoint ℂ} {w : ℕ → ℂ} {i : ∀ k, f.curve.carrier → (F k).curve.carrier}
  (h : f.NumbersFibres q x) (h0 : q 0 = z₀) (h' : f.NumbersFibres q' y) (h1 : q' 0 = z₁)
  (H : ∀ k, (F k).NumbersFibres q (X k)) (H' : ∀ k, (F k).NumbersFibres (p k) (Y k))
  (hp : ∀ k, p k 0 = w k)

/-- **Division by `z - z₀` instead of `z - z₁`.**  Let the domains of stable maps converge, marked
by the fibres over the points `q i` and also marked by those over points `p k i` near `q' i`.
Differentials with values in the pull-backs of `O(1)` that converge when divided by `z - p k 0` do
so when divided by `z - q 0`. -/
theorem tendsToVector_division (hd : 0 < d) (hw : Tendsto w atTop (𝓝 z₁))
    (L : IsNearLimit h.curve (fun k => (H k).curve) i)
    (L' : IsNearLimit h'.curve (fun k => (H' k).curve) i)
    {θ : ∀ k, lineForms (F k).curve.node (F k).toFun 1} {θ₀ : lineForms f.curve.node f.toFun 1}
    (hθ : (poleBundle g (zeroMarks n d)).TendsToVector (C := h'.curve) (D := fun k => (H' k).curve)
      i (fun k => (H' k).isFibreIso.division (hp k) (θ k)) (h'.isFibreIso.division h1 θ₀)) :
    (poleBundle g (zeroMarks n d)).TendsToVector (C := h.curve) (D := fun k => (H k).curve)
      i (fun k => (H k).isFibreIso.division h0 (θ k)) (h.isFibreIso.division h0 θ₀) := by
  have h2 := (congrArg₂ (TendsToForm atTop i (range (specialPoint h'.curve)))
    (funext fun k => (H' k).coe_division (hp k) (θ k)) (h'.coe_division h1 θ₀)).mp
      (tendsToForm_of_tendsToVector L' hθ)
  have h3 := tendsToForm_divideForm (w₀ := fun _ => z₀)
    (B := range (specialPoint h'.curve) ∪ (h.curve.branchSet ∪ range h.curve.mark)) θ₀.2
    (fun k => (θ k).2) (fun x hx y hy => h.isFibreMap.tendsto_apply (fun k => (H k).isFibreMap)
      h.injective_value hd L (fun h => hx (.inr h)) hy) tendsto_const_nhds hw
    fun x hx => h2 x fun h => hx (.inl h)
  refine tendsToVector_of_tendsToForm L ?_ ((congrArg₂ (TendsToForm atTop i _)
    (funext fun k => (H k).coe_division h0 (θ k)) (h.coe_division h0 θ₀)).mpr h3)
  refine ((finite_range _).union ((finite_branchSet h.curve).union (finite_range _))).union ?_
  rw [insert_eq, preimage_union, ← h0, ← h1, h.preimage_eq, h'.preimage_eq]
  exact (finite_range _).union (finite_range _)

variable [Finite ι] {v : ∀ k, ι → (F k).Obstruction} {v₀ : ι → f.Obstruction}

/-- Families of vectors that converge as they are read over the points `q i` do so as they are read
over the points `p k i`. -/
theorem tendsToVector_vector (hd : 0 < d) (hw : Tendsto w atTop (𝓝 z₁))
    (L : IsNearLimit h.curve (fun k => (H k).curve) i)
    (L' : IsNearLimit h'.curve (fun k => (H' k).curve) i)
    (hv : (fibreBundle ι g n d).TendsToVector (C := h.curve) (D := fun k => (H k).curve) i
      (fun k => (H k).vector h0 (v k)) (h.vector h0 v₀)) :
    (fibreBundle ι g n d).TendsToVector (C := h'.curve) (D := fun k => (H' k).curve) i
      (fun k => (H' k).vector (hp k) (v k)) (h'.vector h1 v₀) := by
  refine (CurveBundle.tendsToVector_pi_iff L').2 fun j =>
    (CurveBundle.tendsToVector_dual_iff L').2 fun φ hφ η η₀ hη => ?_
  have h2 := (CurveBundle.tendsToVector_dual_iff L).1 ((CurveBundle.tendsToVector_pi_iff L).1 hv j)
    φ hφ _ _ (tendsToVector_division h h0 h' h1 (fun k => H (φ k)) (fun k => H' (φ k))
      (fun k => hp (φ k)) hd (hw.comp hφ.tendsto_atTop) (L.comp hφ) (L'.comp hφ)
      (θ := fun k => ((H' (φ k)).isFibreIso.division (hp (φ k))).symm (η k))
      (θ₀ := (h'.isFibreIso.division h1).symm η₀)
      ((congrArg₂ ((poleBundle g (zeroMarks n d)).TendsToVector (C := h'.curve)
        (D := fun k => (H' (φ k)).curve) fun k => i (φ k)) (funext fun k =>
          ((H' (φ k)).isFibreIso.division (hp (φ k))).apply_symm_apply (η k))
            ((h'.isFibreIso.division h1).apply_symm_apply η₀)).mpr hη))
  refine (congrArg₂ (fun a b => Tendsto a atTop (𝓝 b)) (funext fun k => ?_) ?_).mp h2
  · exact congrArg (v (φ k) j) (LinearEquiv.symm_apply_apply _ _)
  · exact congrArg (v₀ j) (LinearEquiv.symm_apply_apply _ _)

omit [Finite ι]

/-- The special points of the domain marked by fibres. -/
theorem NumbersFibres.special_eq :
    h.curve.branchSet ∪ range h.curve.mark = f.curve.specialSet ∪ range x := by
  rw [← toNodalCurve_branchSet, NodalCurve.specialSet, union_assoc]
  exact congrArg _ (Subset.antisymm (range_subset_iff.2 (Fin.addCases
    (fun i => .inl ⟨i, (Fin.append_left _ _ i).symm⟩)
    fun j => .inr ⟨j, (Fin.append_right _ _ j).symm⟩)) (union_subset
      (range_subset_iff.2 fun i => ⟨_, Fin.append_left _ _ i⟩)
      (range_subset_iff.2 fun j => ⟨_, Fin.append_right _ _ j⟩)))

/-- **Converging domains with other fibres as marks.**  Let the domains of stable maps, marked by
the fibres over the points `q i`, converge.  Then, along a subsequence, the domains marked by the
fibres over points `p k i` that tend to points `q' i` converge by the same maps. -/
theorem NumbersFibres.exists_isNearLimit (hd : 0 < d) (hdisj : Disjoint (range q) (range q'))
    (hD : Tendsto (fun k => StableNodalCurve.Moduli.mk (H k).curve) atTop (𝓝 (.mk h.curve)))
    (hp : Tendsto p atTop (𝓝 q')) (hpi : ∀ k, Injective (p k)) :
    ∃ (χ : ℕ → ℕ) (i : ∀ k, f.curve.carrier → (F (χ k)).curve.carrier)
      (H' : ∀ k, (F (χ k)).NumbersFibres (p (χ k)) fun j => i k (y j)), StrictMono χ ∧
        IsNearLimit h.curve (fun k => (H (χ k)).curve) i ∧
          IsNearLimit h'.curve (fun k => (H' k).curve) i := by
  have hs : ∀ j, y j ∉ h.curve.branchSet ∪ range h.curve.mark := fun j => by
    rw [h.special_eq]
    rintro (hj | hj)
    · exact h'.notMem_specialSet j hj
    · obtain ⟨⟨l, m⟩, rfl⟩ := finProdFinEquiv.surjective j
      obtain ⟨k, hk⟩ := hj
      obtain ⟨⟨l', m'⟩, rfl⟩ := finProdFinEquiv.surjective k
      exact disjoint_left.1 hdisj ⟨l', ((h.preimage_eq l').superset ⟨m', rfl⟩).symm⟩
        ⟨l, ((h'.preimage_eq l).superset ⟨m, hk.symm⟩).symm⟩
  obtain ⟨χ, i, hχ, L, hm, hi⟩ := h.isFibreMap.exists_isNodalLimit h.injective_value hd h'.injective
    hs h'.preimage_eq (fun k => (H k).isFibreMap) hD hp
  refine ⟨χ, i, fun k => ⟨hpi _, (hi k).1, fun j hj =>
    (hi k).2.1 j ((H _).special_eq.superset (.inl hj)), (hi k).2.2⟩, hχ,
    L.isNearLimit fun j V hV => .of_forall fun k => ⟨_, mem_of_mem_nhds hV, hm k j⟩, ?_⟩
  exact IsNodalLimit.isNearLimit (C := h'.curve) L (Fin.addCases (fun j V hV => .of_forall fun k =>
    ⟨_, mem_of_mem_nhds hV, by
      rw [h'.mark_castAdd, ← h.mark_castAdd, hm, mark_castAdd, mark_castAdd]⟩) fun j V hV =>
    .of_forall fun k => ⟨_, mem_of_mem_nhds hV, by rw [h'.mark_natAdd, mark_natAdd]⟩)

end

variable [Finite ι]

/-- Families of vectors near `v` over the points `q i` are near `v` over the points `q' i`, and over
all triples of points near `q'`. -/
def FollowsVectors (v : ι → f.Obstruction) (q q' : Fin 3 → OnePoint ℂ) : Prop :=
  ∀ ⦃z₀ z₁ : ℂ⦄ ⦃C C' : StableNodalCurve g (n + 3 * d)⦄
    ⦃μ : ι → Module.Dual ℂ (poleForms C.node (C.mark '' zeroMarks n d))⦄
    ⦃μ' : ι → Module.Dual ℂ (poleForms C'.node (C'.mark '' zeroMarks n d))⦄,
    IsFibreVector v q z₀ μ → IsFibreVector v q' z₁ μ' →
      ∀ O' : Set (fibreBundle ι g n d).Total, IsOpen O' → .mk (V := fibreBundle ι g n d) μ' ∈ O' →
        ∃ O : Set (fibreBundle ι g n d).Total, IsOpen O ∧ .mk (V := fibreBundle ι g n d) μ ∈ O ∧
          ∀ᶠ p in 𝓝 q', ∀ (f₁ : StableMap g n d) (v₁ : ι → f₁.Obstruction)
            (C₁ : StableNodalCurve g (n + 3 * d))
            (μ₁ : ι → Module.Dual ℂ (poleForms C₁.node (C₁.mark '' zeroMarks n d))),
            IsFibreVector v₁ q z₀ μ₁ → .mk (V := fibreBundle ι g n d) μ₁ ∈ O →
              ∃ (z : ℂ) (C₁' : StableNodalCurve g (n + 3 * d))
                (μ₁' : ι → Module.Dual ℂ (poleForms C₁'.node (C₁'.mark '' zeroMarks n d))),
                IsFibreVector v₁ p z μ₁' ∧ .mk (V := fibreBundle ι g n d) μ₁' ∈ O'

/-- The case of triples without common points. -/
theorem followsVectors_of_disjoint (hd : 0 < d) (hq : Injective q) (hq' : Injective q')
    (hdisj : Disjoint (range q) (range q')) (v : ι → f.Obstruction) : FollowsVectors v q q' := by
  intro z₀ z₁ C C' μ₀ μ₀' h₀ h₀' O' hO' hμ'
  have := Fintype.ofFinite ι
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ (OnePoint ℂ)
  by_contra! hcon
  -- sequences of vectors and triples that converge
  obtain ⟨U, hU⟩ := (𝓝 (.mk (V := fibreBundle ι g n d) μ₀ :
    (fibreBundle ι g n d).Total)).exists_antitone_basis
  obtain ⟨T, hT⟩ := (𝓝 q').exists_antitone_basis
  have hinj : ∀ᶠ p : Fin 3 → OnePoint ℂ in 𝓝 q', Injective p ∧ p 0 ≠ OnePoint.infty :=
    (eventually_injective_of_tendsto hq' fun i => (continuous_apply i).tendsto q').and
      (((continuous_apply 0).tendsto q').eventually
        (isOpen_ne.mem_nhds (h₀'.1 ▸ OnePoint.coe_ne_infty z₁)))
  choose p hk hpi hpT using fun k => ((hcon _ isOpen_interior (mem_interior_iff_mem_nhds.2
    (hU.mem k))).and_eventually (hinj.and (hT.mem k))).exists
  choose F w D μ hw hμ hno using hk
  have hp : Tendsto p atTop (𝓝 q') := hT.tendsto hpT
  obtain ⟨x, h, hx⟩ := h₀.exists_vector hq
  choose X H hX using fun k => (hw k).exists_vector hq
  obtain ⟨y, h', hy⟩ := h₀'.exists_vector hq'
  have hlim : Tendsto (fun k => (.mk (V := fibreBundle ι g n d) ((H k).vector (hw k).1 (w k)) :
      (fibreBundle ι g n d).Total)) atTop (𝓝 (.mk (h.vector h₀.1 v))) :=
    hx ▸ (hU.tendsto fun k => interior_subset (hμ k)).congr hX
  -- the marked domains converge, by maps that carry fibres to fibres
  obtain ⟨χ, i, H', hχ, L, L'⟩ := h.exists_isNearLimit h' H hd hdisj
    (((fibreBundle ι g n d).continuous_proj.tendsto _).comp hlim) hp fun k => (hpi k).1
  obtain ⟨χ', hχ', γ, hγ, hvec⟩ := CurveBundle.exists_subseq_of_tendsto_mk L
    (hlim.comp hχ.tendsto_atTop)
  -- the limit is that of the given vectors, up to an automorphism
  obtain ⟨v', hv'⟩ := h.exists_vector_eq h₀.1 ((fibreBundle ι g n d).map γ hγ (h.vector h₀.1 v))
  have hvv : ObstructionBundle.mk v' = .mk v :=
    ((h.isFibreVector h₀.1 v').mk_eq_mk_iff hq hd (h.isFibreVector h₀.1 v)).2 ⟨1, by
      rw [one_smul, hv']
      exact (CurveBundle.Total.mk_eq_mk_iff.2 ⟨γ, hγ, rfl⟩).symm⟩
  rw [← hv'] at hvec
  choose z hz using fun k => OnePoint.ne_infty_iff_exists.1 (hpi k).2
  have hz' : Tendsto z atTop (𝓝 z₁) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff, ← h₀'.1]
    exact (tendsto_pi_nhds.1 hp 0).congr fun k => (hz k).symm
  have h2 := tendsToVector_vector h h₀.1 h' h₀'.1 (fun k => H (χ (χ' k))) (fun k => H' (χ' k))
    (fun k => (hz _).symm) hd (hz'.comp (hχ.comp hχ').tendsto_atTop) (L.comp hχ') (L'.comp hχ') hvec
  obtain ⟨σ, hσ⟩ := ((h'.isFibreVector h₀'.1 v').mk_eq_mk_iff hq' hd h₀').1 hvv
  have h3 := ((continuous_const_smul σ).tendsto _).comp (h2.tendsto_mk (L'.comp hχ'))
  rw [hσ] at h3
  obtain ⟨k, hk⟩ := (h3.eventually (hO'.mem_nhds hμ')).exists
  obtain ⟨C₂, μ₂, h4, h5⟩ := ((H' _).isFibreVector (hz _).symm (w (χ (χ' k)))).exists_smul σ
  exact hno _ _ C₂ μ₂ h4 (h5 ▸ hk)

/-- **Nearby families of vectors are near each other over all triples of points.** -/
theorem followsVectors (hd : 0 < d) (hq : Injective q) (hq' : Injective q')
    (v : ι → f.Obstruction) : FollowsVectors v q q' := by
  intro z₀ z₁ C C' μ μ' h h' O' hO' hμ'
  -- a third triple
  obtain ⟨q'', hq'', hr⟩ := f.exists_three_isRegularValue (((finite_range q).union
    (finite_range q')).union (finite_singleton OnePoint.infty))
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun h => (hr 0).2 (.inr h)
  obtain ⟨C'', hC''⟩ := f.exists_isFibreCurve hd hq'' fun i => (hr i).1
  obtain ⟨e, he⟩ := isFibreCurve_iff.1 hC''
  have h'' := he.exists_isFibreVector hz.symm v
  obtain ⟨O'', hO'', hμ'', hev'⟩ := followsVectors_of_disjoint hd hq'' hq' (disjoint_left.2
    (forall_mem_range.2 fun i hi => (hr i).2 (.inl (.inr hi)))) v h'' h' O' hO' hμ'
  obtain ⟨O, hO, hμ, hev⟩ := followsVectors_of_disjoint hd hq hq'' (disjoint_right.2
    (forall_mem_range.2 fun i hi => (hr i).2 (.inl (.inl hi)))) v h h'' O'' hO'' hμ''
  refine ⟨O, hO, hμ, hev'.mono fun p hp f₁ v₁ C₁ μ₁ h₁ hμ₁ => ?_⟩
  obtain ⟨z', C₂, μ₂, h₂, hμ₂⟩ := hev.self_of_nhds f₁ v₁ C₁ μ₁ h₁ hμ₁
  obtain rfl : z' = z := OnePoint.coe_injective (h₂.1.symm.trans hz.symm)
  exact hp f₁ v₁ C₂ μ₂ h₂ hμ₂

/-- The map to the families of vectors is continuous. -/
theorem continuous_ofFibreVector (hq : Injective q) (hd : 0 < d) (h0 : q 0 = z₀) :
    Continuous (ofFibreVector (ι := ι) (g := g) (n := n) (d := d) h0) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨q', z₁, O', hq', hO', rfl⟩
  refine isOpen_iff_mem_nhds.2 fun x ⟨f, v, C', μ', hv, h', hμ'⟩ => ?_
  obtain ⟨f₁, v₁, C, μ, h1, h2, h3⟩ := (exists_isFibreVector_total h0 x).choose_spec
  obtain ⟨E, hE, hEv⟩ := Quotient.exact (hv.trans h1.symm)
  obtain ⟨O, hO, hμ, hev⟩ := followsVectors hd hq hq' v₁ h2 (h'.of_isIso hE hEv) O' hO' hμ'
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (hO.mem_nhds (h3 ▸ hμ))] with y hy
  obtain ⟨f₂, v₂, C₂, μ₂, h4, h5, h6⟩ := (exists_isFibreVector_total h0 y).choose_spec
  obtain ⟨z, C₃, μ₃, h7, h8⟩ := hev.self_of_nhds f₂ v₂ C₂ μ₂ h5 (h6 ▸ hy)
  obtain rfl : z = z₁ := OnePoint.coe_injective (h7.1.symm.trans h'.1)
  exact ⟨f₂, v₂, C₃, μ₃, h4, h7, h8⟩

end GromovWitten.FixedMaps.StableMap
