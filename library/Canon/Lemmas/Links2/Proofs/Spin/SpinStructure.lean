/-
The spin structures of surfaces and curves of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FundamentalGroup.LoopBasis
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Lemmas.Surface.SpinDoubleCover
import Canon.Lemmas.Surface.SpinFrameBundle
import Canon.Lemmas.Surface.SpinTorsorGeneral
import Canon.Other.Proofs.Skein.SpinStructure

/-!
# Spin structures on surfaces and curves

`Canon.SpinStructure v₀` describes a spin structure on a connected surface or curve by a
homomorphism from the fundamental group of the nonzero tangent vectors to `{1, -1}`, with the value
`-1` on the fibre through the base vector.

* On surfaces it is the official `Surface.SpinStructureB I S v₀`, which asks for the value `-1` on
  every fibre: `Published2.Links.Spin.spinStructureEquiv`.
* On curves it is the official `Manifold.SpinStructureB o p₀`, whose frames are the positive
  tangent vectors: `Published2.Links.Spin.curveSpinStructureEquiv`.

There are no nonzero tangent vectors in dimension zero, so these are all cases.
-/

open scoped Manifold ContDiff Topology
open Module Manifold Manifold.PuncturedTangentBundle
open Published2.Links.Topology (loopRepresents_iff_representsLoop)

noncomputable section

namespace Published2.Links.Spin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-! ### Surfaces -/

section Surfaces

variable [Fact (finrank ℝ E = 2)]

/-- On a surface, a homomorphism to `{1, -1}` that is trivial on one fibre circle through the base
vector is trivial on the kernel of the projection to the surface. -/
theorem sign_eq_one_of_map_proj_eq_one [IsManifold I 1 S] {v : PuncturedTangentBundle I S}
    (ζ : FundamentalGroup (PuncturedTangentBundle I S) v →* ℤˣ) {e : TangentSpace I v.1.1}
    {he : LinearIndependent ℝ ![v.1.2, e]} {c : FundamentalGroup (PuncturedTangentBundle I S) v}
    (hc : FundamentalGroup.RepresentsLoop c (Surface.fibreCircle v e he)) (h1 : ζ c = 1)
    {g : FundamentalGroup (PuncturedTangentBundle I S) v}
    (hg : FundamentalGroup.map proj v g = 1) : ζ g = 1 := by
  obtain ⟨ℓ, hℓ, rfl⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one
    (proj : C(PuncturedTangentBundle I S, S)) exists_isOpen_transport v g hg
  obtain ⟨μ, hμ⟩ := Surface.exists_path_fibreUnits_eq v e he ℓ hℓ
  have h2 := Surface.fibreUnits_one v e he
  obtain ⟨u, hu⟩ := FundamentalGroup.exists_representsLoop_of_eq unitsCircle
    (show unitsCircle 1 = 1 from map_one Circle.toUnits)
  have hrep : FundamentalGroup.RepresentsLoop
      (FundamentalGroup.mapOfEq (Surface.fibreUnits v e he) h2 u)
      (Surface.fibreCircle v e he) := by
    have h3 := hu.mapOfEq (Surface.fibreUnits v e he) h2
    rwa [Surface.fibreUnits_comp_unitsCircle] at h3
  have h4 : ζ.comp (FundamentalGroup.mapOfEq (Surface.fibreUnits v e he) h2) = 1 := by
    refine (eq_one_or_eq_windingSign_unitsDirection _).resolve_right fun h => ?_
    have h5 : FundamentalGroup.windingSign unitsDirection 1 u = -1 :=
      FundamentalGroup.windingSign_eq_neg_one_of_antipodal _ hu fun z => by
        rw [unitsDirection_unitsCircle, unitsDirection_unitsCircle]
    rw [← h, MonoidHom.comp_apply, ← isConj_iff_eq.1 (ζ.map_isConj (hc.isConj hrep)), h1] at h5
    exact absurd h5 (by decide)
  have h6 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
      FundamentalGroup.mapOfEq (Surface.fibreUnits v e he) h2
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
    rw [FundamentalGroup.mapOfEq_apply]
    change Path.Homotopic.Quotient.mk ℓ = (Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.mk μ) (Surface.fibreUnits v e he)).cast _ _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    exact Path.ext (funext fun t => (hμ t).symm)
  rw [h6]
  exact DFunLike.congr_fun h4 _

/-- On a surface, a homomorphism to `{1, -1}` that is `-1` on the fibre circles through the base
vector is `-1` on all fibre circles. -/
theorem sign_fibreCircle_eq_neg_one [IsManifold I 1 S] {v₀ : PuncturedTangentBundle I S}
    {ζ : FundamentalGroup (PuncturedTangentBundle I S) v₀ →* ℤˣ}
    (h₀ : ∀ (e : TangentSpace I v₀.1.1) (he : LinearIndependent ℝ ![v₀.1.2, e])
      (g : FundamentalGroup (PuncturedTangentBundle I S) v₀),
      FundamentalGroup.RepresentsLoop g (Surface.fibreCircle v₀ e he) → ζ g = -1)
    (v : PuncturedTangentBundle I S) (e : TangentSpace I v.1.1)
    (he : LinearIndependent ℝ ![v.1.2, e]) (g : FundamentalGroup (PuncturedTangentBundle I S) v₀)
    (hg : FundamentalGroup.RepresentsLoop g (Surface.fibreCircle v e he)) : ζ g = -1 := by
  obtain ⟨q⟩ : Nonempty (Path v₀ v) := by
    obtain ⟨q, -⟩ := hg
    exact ⟨q.cast rfl (Surface.fibreCircle_one v e he).symm⟩
  refine (Int.units_eq_one_or (ζ g)).resolve_left fun h1 => ?_
  obtain ⟨e₀, he₀⟩ := Surface.exists_linearIndependent_tangent v₀
  obtain ⟨g₀, hg₀⟩ := Surface.exists_representsLoop_fibreCircle v₀ e₀ he₀
  let A := FundamentalGroup.fundamentalGroupMulEquivOfPath q
  have h2 : (ζ.comp A.symm.toMonoidHom) (A g₀) = 1 :=
    sign_eq_one_of_map_proj_eq_one (ζ.comp A.symm.toMonoidHom)
      ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 hg)
      (by simpa [A] using h1)
      (Surface.map_proj_eq_one_of_representsLoop_fibreCircle
        ((FundamentalGroup.representsLoop_mulEquivOfPath_iff q).2 hg₀))
  have h3 : ζ g₀ = 1 := by simpa using h2
  rw [h₀ e₀ he₀ g₀ hg₀] at h3
  exact absurd h3 (by decide)

omit [Fact (finrank ℝ E = 2)] in
/-- The loop that turns once in the fibre of a nonzero tangent vector is the fibre circle. -/
theorem fibreCircle_exp [IsManifold I ∞ S] (v : PuncturedTangentBundle I S)
    (e : TangentSpace I v.1.1) (he : LinearIndependent ℝ ![v.1.2, e]) (s : ℝ) :
    Surface.fibreCircle v e he (Circle.exp (2 * Real.pi * s)) =
      Canon.NonzeroTangent.fibreLoop v e he s := by
  apply Subtype.ext
  refine congrArg (Bundle.TotalSpace.mk v.1.1) ?_
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

/-- **Spin structures on a connected surface are the same in both forms**: the bijection keeps the
homomorphism from the fundamental group of the nonzero tangent vectors to `{1, -1}`. -/
@[simps]
def spinStructureEquiv [IsManifold I ∞ S] [ConnectedSpace S] (v₀ : PuncturedTangentBundle I S) :
    Canon.SpinStructure v₀ ≃ Surface.SpinStructureB I S v₀ where
  toFun σ :=
    { toMonoidHom := σ.sign
      map_fibreCircle := sign_fibreCircle_eq_neg_one fun e he g hg => σ.sign_fibre e he g
        ((loopRepresents_iff_representsLoop (fibreCircle_exp v₀ e he)).2 hg)
      isOrientable := σ.isSmoothlyOrientable.map Orientation.ofOther }
  invFun ξ :=
    { finrank_le_two := (Fact.out : finrank ℝ E = 2).le
      isSmoothlyOrientable := ξ.isOrientable.map Orientation.toOther
      pathConnected :=
        have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I S
        pathConnectedSpace_iff_connectedSpace.2 inferInstance
      sign := ξ.toMonoidHom
      sign_fibre := fun e he g hg => ξ.map_fibreCircle v₀ e he g
        ((loopRepresents_iff_representsLoop (fibreCircle_exp v₀ e he)).1 hg) }
  left_inv _ := rfl
  right_inv _ := rfl

end Surfaces

/-! ### Curves -/

section Curves

/-- In dimension one a nonzero tangent vector is a vector of an oriented frame exactly when it
makes an oriented frame. -/
theorem mem_range_frameVector_iff [IsManifold I 1 S] (o : Manifold.Orientation I S)
    (hd : finrank ℝ E = 1) (i : Fin (finrank ℝ E)) (v : PuncturedTangentBundle I S) :
    v ∈ Set.range (Surface.frameVector o i) ↔ IsOrientedFrame o (v.1.1, fun _ => v.1) := by
  constructor
  · rintro ⟨p, rfl⟩
    have h : (fun _ => (Surface.frameVector o i p).1) = p.1.2 := funext fun j => by
      rw [Surface.frameVector_coe, Fin.ext (by omega : (i : ℕ) = j)]
    rw [h]
    exact p.2
  · intro h
    exact ⟨⟨(v.1.1, fun _ => v.1), h⟩, rfl⟩

/-- On a curve, being positive is locally constant on the nonzero tangent vectors. -/
theorem isClopen_range_frameVector [IsManifold I 1 S] (o : Manifold.Orientation I S)
    (hd : finrank ℝ E = 1) (i : Fin (finrank ℝ E)) :
    IsClopen (Set.range (Surface.frameVector o i)) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hi : ∀ j k : Fin (finrank ℝ E), j = k := fun j k => Fin.ext (by omega)
  have : Subsingleton (Fin (finrank ℝ E)) := ⟨hi⟩
  have : Nonempty (Fin (finrank ℝ E)) := ⟨i⟩
  have key : IsLocallyConstant fun v : PuncturedTangentBundle I S =>
      v ∈ Set.range (Surface.frameVector o i) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun v₀ => ?_
    set x₀ : S := v₀.1.1 with hx₀
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Basis (Fin (finrank ℝ E)) ℝ E, b₀.orientation = o.toFun x₀ :=
      let o₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x₀
      ⟨o₀.someBasis (Fintype.card_fin _), o₀.someBasis_orientation (Fintype.card_fin _)⟩
    -- the coordinate of a vector in the chart at `x₀`, positive for the positive vectors
    let d : PuncturedTangentBundle I S → ℝ := fun v =>
      b₀.coord i (trivializationAt E (TangentSpace I) x₀ v.1).2
    have hproj : Continuous fun v : PuncturedTangentBundle I S => v.1.1 := proj.continuous
    have hd' : ∀ᶠ v in 𝓝 v₀, v ∈ Set.range (Surface.frameVector o i) ↔ 0 < d v := by
      filter_upwards [hproj.continuousAt.eventually (o.locally_const x₀)] with v hv
      obtain ⟨A, hA, hAo⟩ := hv
      let b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x₀) := b₀
      have hb : (b.map A.symm).orientation = o.toFun v.1.1 := by
        rw [Basis.orientation_map, show b.orientation = o.toFun x₀ from hb₀, ← hAo,
          ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
      rw [mem_range_frameVector_iff o hd]
      refine (Surface.isOrientedFrame_mk_iff_det_pos _ hb fun _ => v.1.2).trans ?_
      rw [Basis.det_map, LinearEquiv.symm_symm, Basis.det_apply,
        Matrix.det_eq_elem_of_subsingleton _ i]
      have h1 : b.toMatrix (fun _ => A v.1.2) i i = d v := by
        rw [Basis.toMatrix_apply, hA]
        rfl
      exact h1 ▸ Iff.rfl
    have hc : ContinuousAt d v₀ := by
      refine (LinearMap.continuous_of_finiteDimensional (b₀.coord i)).continuousAt.comp
        (continuous_snd.continuousAt.comp (ContinuousAt.comp ?_
          continuous_subtype_val.continuousAt))
      exact (trivializationAt E (TangentSpace I) x₀).continuousAt (by
        rw [Bundle.Trivialization.mem_source]
        exact FiberBundle.mem_baseSet_trivializationAt' x₀)
    have hne : d v₀ ≠ 0 := by
      have h1 : d v₀ = b₀.coord i (v₀.1.2 : E) :=
        congrArg (b₀.coord i) (trivializationAt_snd_of_fst_eq rfl)
      rw [h1]
      intro h0
      exact v₀.2 (b₀.forall_coord_eq_zero_iff.1 fun j => by rw [hi j i]; exact h0)
    have h0 := hd'.self_of_nhds
    rcases hne.lt_or_gt with h | h
    · filter_upwards [hd', hc.eventually (gt_mem_nhds h)] with v hv hv'
      exact propext (iff_of_false (fun h' => (hv.1 h').not_gt hv') fun h' => (h0.1 h').not_gt h)
    · filter_upwards [hd', hc.eventually (lt_mem_nhds h)] with v hv hv'
      exact propext (iff_of_true (hv.2 hv') (h0.2 h))
  have h := key.isClopen_fiber True
  rwa [show {x | (x ∈ Set.range (Surface.frameVector o i)) = True} =
    Set.range (Surface.frameVector o i) from Set.ext fun x => by
      simp] at h

/-- On a curve, sending an oriented frame to its only vector is a bijection of fundamental groups
onto those of the nonzero tangent vectors. -/
theorem bijective_map_frameVector [IsManifold I 1 S] {o : Manifold.Orientation I S}
    (hd : finrank ℝ E = 1) (i : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle o) :
    Function.Bijective (FundamentalGroup.map (Surface.frameVector o i) p₀) := by
  have h : (fun v : PuncturedTangentBundle I S =>
      ((v.1.1, fun _ => v.1) : S × (Fin (finrank ℝ E) → TangentBundle I S))) ∘
        Surface.frameVector o i = Subtype.val := funext fun p =>
    Prod.ext rfl (funext fun j => by
      show (Surface.frameVector o i p).1 = p.1.2 j
      rw [Surface.frameVector_coe, Fin.ext (by omega : (i : ℕ) = j)])
  refine FundamentalGroup.map_bijective_of_isClopen_range _ ⟨?_, ?_⟩
    (isClopen_range_frameVector o hd i) p₀
  · exact Topology.IsInducing.of_comp (Surface.frameVector o i).continuous
      ((proj.continuous).prodMk (continuous_pi fun _ => continuous_subtype_val))
      (h ▸ Topology.IsInducing.subtypeVal)
  · exact Function.Injective.of_comp (h ▸ Subtype.val_injective)

/-- Every nonzero tangent vector of an orientable curve is an oriented frame for an orientation. -/
theorem exists_frameVector_eq [FiniteDimensional ℝ E] [IsManifold I 1 S]
    (ho : IsOrientableB I S) (hd : finrank ℝ E = 1) (i : Fin (finrank ℝ E))
    (v : PuncturedTangentBundle I S) :
    ∃ (o : Manifold.Orientation I S) (p : OrientedFrameBundle o),
      Surface.frameVector o i p = v := by
  obtain ⟨o⟩ := ho
  have hs : ∀ j k : Fin (finrank ℝ E), j = k := fun j k => Fin.ext (by omega)
  have : Subsingleton (Fin (finrank ℝ E)) := ⟨hs⟩
  have : Nonempty (Fin (finrank ℝ E)) := ⟨i⟩
  let w : E := v.1.2
  let b : Basis (Fin (finrank ℝ E)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank (b := fun _ => w)
      (LinearIndependent.of_subsingleton i v.2) (Fintype.card_fin _)
  have hb : ∀ j, b j = w := fun j => by rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have key : ∀ o : Manifold.Orientation I S, o.toFun v.1.1 = b.orientation →
      v ∈ Set.range (Surface.frameVector o i) := fun o h =>
    (mem_range_frameVector_iff o hd i v).2 ⟨b, h.symm, fun j =>
      congrArg (Bundle.TotalSpace.mk v.1.1) (hb j).symm⟩
  rcases b.orientation_eq_or_eq_neg (o.toFun v.1.1) with h | h
  · exact ⟨o, key o h⟩
  · exact ⟨-o, key (-o) ((congrArg (-·) h).trans (neg_neg b.orientation))⟩

/-- **Spin structures on a connected curve are the same in both forms**: the homomorphisms from the
fundamental group of the nonzero tangent vectors to `{1, -1}` at a positive vector are those from
the fundamental group of the oriented frames. -/
def curveSpinStructureEquiv [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ConnectedSpace S]
    {o : Manifold.Orientation I S} (hd : finrank ℝ E = 1) (i : Fin (finrank ℝ E))
    (p₀ : OrientedFrameBundle o) :
    Canon.SpinStructure (Surface.frameVector o i p₀) ≃ Manifold.SpinStructureB o p₀ where
  toFun σ := ⟨σ.sign.comp (FundamentalGroup.map (Surface.frameVector o i) p₀),
    fun _ j k hjk => absurd (Fin.ext (by omega)) hjk⟩
  invFun ξ :=
    { finrank_le_two := by omega
      isSmoothlyOrientable := ⟨o.toOther⟩
      pathConnected :=
        have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I S
        pathConnectedSpace_iff_connectedSpace.2 inferInstance
      sign := ξ.1.comp
        (MulEquiv.ofBijective _ (bijective_map_frameVector hd i p₀)).symm.toMonoidHom
      sign_fibre := fun w hw => by
        have h : LinearIndependent ℝ (![(Surface.frameVector o i p₀).1.2, w] : Fin 2 → E) := hw
        have h' := h.fintype_card_le_finrank
        rw [Fintype.card_fin, hd] at h'
        omega }
  left_inv σ := by
    have h : (σ.sign.comp (FundamentalGroup.map (Surface.frameVector o i) p₀)).comp
        (MulEquiv.ofBijective _ (bijective_map_frameVector hd i p₀)).symm.toMonoidHom = σ.sign :=
      MonoidHom.ext fun g => congrArg σ.sign
        ((MulEquiv.ofBijective _ (bijective_map_frameVector hd i p₀)).apply_symm_apply g)
    obtain ⟨_, _, _, s, _⟩ := σ
    exact (Canon.SpinStructure.mk.injEq ..).mpr h
  right_inv ξ := by
    refine Subtype.ext (MonoidHom.ext fun g => congrArg ξ.1 ?_)
    exact (MulEquiv.ofBijective _ (bijective_map_frameVector hd i p₀)).symm_apply_apply g

/-- The homomorphism of the corresponding class of oriented frames. -/
@[simp]
theorem coe_curveSpinStructureEquiv [FiniteDimensional ℝ E] [IsManifold I ∞ S] [ConnectedSpace S]
    {o : Manifold.Orientation I S} (hd : finrank ℝ E = 1) (i : Fin (finrank ℝ E))
    (p₀ : OrientedFrameBundle o) (σ : Canon.SpinStructure (Surface.frameVector o i p₀)) :
    (curveSpinStructureEquiv hd i p₀ σ).1 =
      σ.sign.comp (FundamentalGroup.map (Surface.frameVector o i) p₀) :=
  rfl

end Curves

end Published2.Links.Spin
