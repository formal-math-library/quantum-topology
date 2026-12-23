/-
Involutions which act on functions and self-dual forms.
-/
import Canon.Lemmas.Manifold.FixedInvolution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FormAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OnCover
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Involution
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Twisted

/-!
# Functions and self-dual forms under an involution

An involution of a four-manifold acts on the functions and self-dual forms.  At a fixed point this
action is not the identity, if a tangent vector is fixed: a rotation which keeps the self-dual forms
and a vector is the identity, and then the involution is the identity near this point.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isMoving_of_isCovered`: the bundle over the quotient is
  that of functions and self-dual forms on a part, and a cylinder on the other.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Matrix Manifold Set Filter
open FurtherProofs.PropertyP (leftMatrix quaternionTurn)
open FurtherProofs.InstantonKnot (sum_mul_smul quaternionTurn_mul_apply quaternionTurn_one
  transpose_mem transpose_mul_of_mem)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- Left multiplications move a vector other than zero to all vectors. -/
private theorem exists_leftMatrix_mulVec {u : Fin 4 → ℝ} (hu : u ≠ 0) (x : Fin 4 → ℝ) :
    ∃ p, leftMatrix p *ᵥ u = x := by
  let e := Quaternion.equivTuple ℝ
  have h1 (p q : ℍ[ℝ]) : leftMatrix p *ᵥ e q = e (p * q) := by
    ext i
    fin_cases i <;> simp [e, leftMatrix, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have h2 : e.symm u ≠ 0 := fun h => hu <| by
    rw [← e.apply_symm_apply u, h]
    ext i
    fin_cases i <;> rfl
  refine ⟨e.symm x * (e.symm u)⁻¹, ?_⟩
  have h3 := h1 (e.symm x * (e.symm u)⁻¹) (e.symm u)
  rwa [inv_mul_cancel_right₀ h2, e.apply_symm_apply, e.apply_symm_apply] at h3

/-- A rotation which keeps the self-dual forms and a vector is the identity. -/
private theorem eq_one_of_quaternionTurn {D : Matrix (Fin 4) (Fin 4) ℝ}
    (hD : D ∈ specialOrthogonalGroup (Fin 4) ℝ) (h : ∀ p, quaternionTurn D p = p) {u : Fin 4 → ℝ}
    (hu : u ≠ 0) (h0 : D *ᵥ u = u) : D = 1 := by
  refine ext_of_mulVec_single fun i => ?_
  obtain ⟨p, hp⟩ := exists_leftMatrix_mulVec hu (Pi.single i 1)
  rw [← hp, mulVec_mulVec, PropertyP.mul_leftMatrix hD, h, ← mulVec_mulVec, h0, one_mulVec]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- If a move keeps the self-dual forms at a fixed point and one tangent vector, then its derivative
there is the identity. -/
private theorem mfderiv_move_eq_self {T : MetricFrame I X 4} {m : Move I X} {y : Cover I X}
    (hy : y ∈ (move m).source) (hym : move m y = y)
    (h : ∀ p, T.selfDualAlgebra.along m (fun _ => p) y = p) {v : E} (hv : v ≠ 0)
    (hmv : (mfderiv I I (move m) y : E → E) v = v) (w : E) :
    (mfderiv I I (move m) y : E → E) w = w := by
  set k := T.cover.index y
  have hk : y ∈ T.cover.source k := T.cover.mem_source_index y
  set R := T.cover.turn k y
  set R' := T.cover.turn (T.carry m k) (move m y)
  have hR : R ∈ specialOrthogonalGroup (Fin 4) ℝ := T.cover.turn_mem k y
  have hR' : R' ∈ specialOrthogonalGroup (Fin 4) ℝ := T.cover.turn_mem _ _
  set f : Fin 4 → E := fun j => T.cover.frame j y
  -- the derivative in the frame
  have h1 (i : Fin 4) : (mfderiv I I (move m) y : E → E) (f i) = ∑ j, (Rᵀ * R') i j • f j := by
    have h2 : f i = ∑ a, R a i • (T.cover.gauge k a y : E) := T.cover.frame_eq_sum_gauge k i y
    have h3 (a : Fin 4) : (mfderiv I I (move m) y : E → E) (T.cover.gauge k a y) =
        ∑ j, R' a j • f j := by
      refine (T.mfderiv_gauge a hy hk).trans (Finset.sum_congr rfl fun j _ => ?_)
      exact congrArg (fun z => R' a j • (T.cover.frame j z : E)) hym
    rw [sum_mul_smul, congrArg (mfderiv I I (move m) y : E → E) h2]
    refine (map_sum (mfderiv I I (move m) y) _ _).trans (Finset.sum_congr rfl fun a _ => ?_)
    exact (map_smul (mfderiv I I (move m) y) _ _).trans (congrArg (R a i • ·) (h3 a))
  -- it keeps the self-dual forms
  have h2 (p : ℍ[ℝ]) : quaternionTurn (Rᵀ * R') p = p := by
    have h3 : T.selfDualAlgebra.cover.turn (T.carry m k) (move m y) p =
        T.selfDualAlgebra.cover.turn k y p := (LinearIsometryEquiv.symm_apply_eq _).1 (h p)
    have h4 : quaternionTurn R' p = quaternionTurn R p := (T.cover.selfDualAlgebra_turn _ _
      p).symm.trans (h3.trans (T.cover.selfDualAlgebra_turn _ _ p))
    rw [quaternionTurn_mul_apply (transpose_mem hR) hR', h4,
      ← quaternionTurn_mul_apply (transpose_mem hR) hR, transpose_mul_of_mem hR, quaternionTurn_one]
  -- the derivative of a vector
  have h3 (w : E) : (mfderiv I I (move m) y : E → E) w =
      ∑ j, ((fun i => T.cover.coeff i y w) ᵥ* (Rᵀ * R')) j • f j := by
    have h4 : w = ∑ i, T.cover.coeff i y w • f i := (T.cover.sum_coeff_smul y w).symm
    have h5 (c : Fin 4 → ℝ) :
        ∑ i, c i • ∑ j, (Rᵀ * R') i j • f j = ∑ j, (c ᵥ* (Rᵀ * R')) j • f j := by
      simp only [Finset.smul_sum, smul_smul, vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    exact (congrArg (mfderiv I I (move m) y : E → E) h4).trans
      ((map_sum (mfderiv I I (move m) y) _ _).trans ((Finset.sum_congr rfl fun i _ =>
        (map_smul (mfderiv I I (move m) y) _ _).trans
          (congrArg (T.cover.coeff i y w • ·) (h1 i))).trans (h5 _)))
  set u : Fin 4 → ℝ := fun i => T.cover.coeff i y v
  have h4 : ∑ i, u i • f i = v := T.cover.sum_coeff_smul y v
  have hu : u ≠ 0 := fun h0 => hv <| by
    rw [← h4, h0]
    simp
  have hD := mul_mem (transpose_mem hR) hR'
  have h5 : u ᵥ* (Rᵀ * R') = u := congrFun (T.cover.eq_of_sum_smul_frame_eq (x := y)
    (A := fun _ => u ᵥ* (Rᵀ * R')) (B := fun _ => u) fun _ => (h3 v).symm.trans
      (hmv.trans h4.symm)) 0
  have h6 : (Rᵀ * R') *ᵥ u = u := by
    conv_lhs => rw [← h5, ← mulVec_transpose, mulVec_mulVec]
    rw [(mem_orthogonalGroup_iff (Fin 4) ℝ).1 (mem_specialOrthogonalGroup_iff.1 hD).1, one_mulVec]
  rw [h3, eq_one_of_quaternionTurn hD h2 hu h6, vecMul_one]
  exact T.cover.sum_coeff_smul y w

/-- Smooth sections which agree at points near `y` agree at `y`. -/
private theorem eq_of_frequently {n : ℕ} {T : InstantonKnot.MetricFrame I (Cover I X) n}
    {G : InstantonKnot.MetricBundle T ℍ[ℝ]} {a b : Cover I X → ℍ[ℝ]} {y : Cover I X}
    (ha : G.IsSmoothAt a y) (hb : G.IsSmoothAt b y) (h : ∃ᶠ w in 𝓝 y, a w = b w) : a y = b y := by
  have h1 {a : Cover I X → ℍ[ℝ]} (ha : G.IsSmoothAt a y) : ContinuousAt (G.read (T.index y) a) y :=
    ContMDiffAt.continuousAt ha
  exact (G.turn (T.index y) y).injective (tendsto_nhds_unique_of_frequently_eq (h1 ha) (h1 hb)
    (h.mono fun w hw => congrArg (G.turn (T.index y) w) hw))

variable {T : MetricFrame I X 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  [CompactSpace (Cover (𝓡 3) N.Slice)] {s : Finset (Move I X)} {m : Move I X}
  {s' : Finset (Move (𝓡 3) N.Slice)} {m' : Move (𝓡 3) N.Slice}

/-- **Functions and self-dual forms are moved** at the fixed points of an involution, if they are
not isolated. -/
theorem QuaternionBundle.isMoving_of_isCovered [I.Boundaryless] [T2Space X]
    (hs : OrbifoldSpace.IsInvolution s m)
    (hs' : OrbifoldSpace.IsInvolution s' m') (hN : N.bundle.IsMoving m') {O : Set X}
    (hO : IsOpen O) {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hFO : F.toMetricBundle.IsCovered T.selfDualAlgebra.toMetricBundle (.ofSet O hO) U)
    (hm : ∀ y, proj y ∈ O → move m y = y →
      ∃ v : E, v ≠ 0 ∧ (mfderiv I I (move m) y : E → E) v = v)
    {e : OpenPartialHomeomorph (ℝ × N.onCover.Slice) (Cover I X)}
    (he : N.onCover.bundle.toMetricBundle.cylinder.IsIdentification F.onCover.toMetricBundle e)
    (hem : ∀ q ∈ e.source, (q.1, move m' q.2) ∈ e.source ∧ move m (e q) = e (q.1, move m' q.2))
    (h : ∀ y, proj y ∈ O ∨ y ∈ e.target) : F.IsMoving m := by
  have hms (y : Cover I X) : y ∈ (move m).source := hs.source_eq ▸ mem_univ y
  intro y
  by_contra! hc
  have hval (p : ℍ[ℝ]) : ∃ c, F.onCover.IsSmooth c ∧ c y = p := by
    obtain ⟨c, h1, h2⟩ := F.onCover.exists_read_eventuallyEq (T.cover.mem_source_index y)
      (F.onCover.turn (T.cover.index y) y p)
    exact ⟨c, h1, (F.onCover.turn (T.cover.index y) y).injective h2.self_of_nhds⟩
  have hcongr (c c' : Cover I X → ℍ[ℝ]) (h0 : c (move m y) = c' (move m y)) :
      F.along m c y = F.along m c' y := by
    rw [MetricBundle.along, MetricBundle.along, h0]
  have hy : move m y = y := by
    by_contra hne
    obtain ⟨c, h1, h2⟩ := hval 1
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.1
      (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
    have h3 := hc (fun z => f z • c z) (InstantonKnot.MetricBundle.isSmooth_iff.2 fun z =>
      InstantonKnot.MetricBundle.IsSmoothAt.smul (f.contMDiff z) (h1.isSmoothAt z))
    have h4 : f (move m y) = 0 := image_eq_zero_of_notMem_tsupport fun h => hf h rfl
    rw [hcongr _ 0 (by simp [h4]), f.eq_one, one_smul, h2] at h3
    simp [MetricBundle.along] at h3
  have key (p : ℍ[ℝ]) : F.along m (fun _ => p) y = p := by
    obtain ⟨c, h1, rfl⟩ := hval p
    exact (hcongr _ c (by rw [hy])).trans (hc c h1)
  rcases h y with hyO | hye
  · obtain ⟨Φ, -, hΦ, hΦU⟩ := exists_isCovered_onCover hU hFO
    have hOy := (hO.preimage continuous_proj).mem_nhds hyO
    have h1 (p : ℍ[ℝ]) : T.selfDualAlgebra.along m (fun _ => p) y = p := by
      obtain ⟨c, hc1, hc2⟩ := hval ((Φ y).symm p)
      have h2 {a : Cover I X → ℍ[ℝ]} (ha : F.onCover.IsSmoothAt a y) :
          T.selfDualAlgebra.onCover.IsSmoothAt (fun w => Φ w (a w)) y :=
        hΦ.isSmoothAt (j := .ofSet _ (hO.preimage continuous_proj)) contMDiffOn_id hyO ha
      have h3 : T.selfDualAlgebra.along m (fun w => Φ w (c w)) y = Φ y (F.along m c y) := by
        refine eq_of_frequently (G := T.selfDualAlgebra.onCover.toMetricBundle)
          (b := fun w => Φ w (F.along m c w))
          (T.selfDualAlgebra.isSmoothAt_along (hy.symm ▸ h2 (hc1.isSmoothAt y)) (hms y))
          (h2 (F.isSmoothAt_along (hc1.isSmoothAt _) (hms y)))
          ((mem_closure_iff_frequently.1 (dense_regular y)).mp ?_)
        filter_upwards [hOy] with w hw hr
        rw [T.selfDualAlgebra.along_eq ⟨hms w, .inl hr⟩, F.along_eq ⟨hms w, .inl hr⟩, hΦU w hr hw,
          hΦU _ ((move_mem_regular_iff m (hms w)).2 hr) (by rwa [hs.proj_move]), hs.proj_move]
      rw [hc c hc1, hc2, LinearIsometryEquiv.apply_symm_apply] at h3
      refine Eq.trans ?_ h3
      rw [MetricBundle.along, MetricBundle.along, hy, hc2, LinearIsometryEquiv.apply_symm_apply]
    obtain ⟨v, hv, hmv⟩ := hm y hyO hy
    obtain ⟨w, hr, hw⟩ := ((mem_closure_iff_frequently.1 (dense_regular y)).and_eventually
      (eventually_eq_of_mfderiv_eq_id (ι := move m)
        (contMDiffOn_univ.1 (hs.source_eq ▸ contMDiffOn_move m)) hs.move_move hy
        (mfderiv_move_eq_self (hms y) hy h1 hv hmv))).exists
    exact hs.move_ne hr hw
  · set q := e.symm y
    have hq : q ∈ e.source := e.map_target hye
    obtain ⟨c', hc', hne⟩ := hN q.2
    have h1 {a : N.onCover.Slice → ℍ[ℝ]} (ha : N.onCover.bundle.IsSmoothAt a q.2) :
        F.onCover.IsSmoothAt (fun w => a (e.symm w).2) y :=
      he.isCovered.isSmoothAt he.contMDiffOn_symm hye (f := fun q => a q.2)
        (ContMDiffAt.comp q ha contMDiffAt_snd)
    have hz' : q.2 ∈ (move m').source := hs'.source_eq ▸ mem_univ _
    have h2 : ∃ᶠ w in 𝓝 y, w ∈ e.target ∩ e.symm ⁻¹' (Prod.snd ⁻¹' regular) ∩ regular := by
      refine mem_closure_iff_frequently.1 (closure_minimal
        (dense_regular.open_subset_closure_inter (e.isOpen_inter_preimage_symm
          (isOpen_regular.preimage continuous_snd))) isClosed_closure
            (mem_closure_iff_frequently.2 ?_))
      rw [← e.right_inv hye, ← e.map_nhds_eq hq, frequently_map]
      refine ((mem_closure_iff_frequently.1 (dense_regular.preimage isOpenMap_snd q)).and_eventually
        (e.open_source.mem_nhds hq)).mono fun w hw => ⟨e.map_source hw.2, ?_⟩
      exact (congrArg (fun z => z.2 ∈ (regular : Set (Cover (𝓡 3) N.Slice)))
        (e.left_inv hw.2)).mpr hw.1
    have h3 : F.along m (fun w => c' (e.symm w).2) y = N.bundle.along m' c' q.2 := by
      refine eq_of_frequently (G := F.onCover.toMetricBundle)
        (b := fun w => N.bundle.along m' c' (e.symm w).2)
        (F.isSmoothAt_along (hy.symm ▸ h1 (hc'.isSmoothAt _)) (hms y))
        (h1 (N.bundle.isSmoothAt_along (hc'.isSmoothAt _) hz')) (h2.mono fun w hw => ?_)
      obtain ⟨h4, h5⟩ := hem _ (e.map_target hw.1.1)
      rw [e.right_inv hw.1.1] at h5
      rw [F.along_eq ⟨hms w, .inl hw.2⟩, h5,
        N.bundle.along_eq ⟨hs'.source_eq ▸ mem_univ _, .inl hw.1.2⟩]
      exact congrArg (fun z => c' z.2) (e.left_inv h4)
    refine hne (h3.symm.trans ((hcongr _ (fun _ => c' q.2) ?_).trans (key _)))
    rw [hy]

end FurtherProofs.Orbifold
