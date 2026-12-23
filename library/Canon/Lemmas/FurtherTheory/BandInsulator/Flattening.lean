/-
Spectral flattening of gapped Hamiltonians and the inverse of a phase.
-/
import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.KTheory.KaroubiInverse

/-!
# Spectral flattening

On any lattice system a gapped field on the band is the field of a Hamiltonian, so every admissible
Hamiltonian is joined through admissible ones to one that squares to the identity, its sign.
Through the Bloch transform the pair with its two Hamiltonians exchanged has the negative phase.

## Main results

* `FurtherTheory.BandInsulator.exists_path_involution`: the flattening path.
* `FurtherTheory.BandInsulator.crystallineSystem_exists_homotopic_involution`,
  `FurtherTheory.BandInsulator.insulatorPair_exists_homotopic_involution`: systems and pairs.
* `FurtherTheory.BandInsulator.phases_mk_add_mk_swap`: the exchanged pair is the inverse.
-/

noncomputable section

open KTheory MeasureTheory Matrix
open scoped InnerProductSpace

namespace FurtherTheory.BandInsulator

open AltlandZirnbauer AltlandZirnbauer.LatticeSystem
open FreeFermion (cj cjVec sgn)

variable {d : ℕ} {σ : LatticeSymmetry d}

section Field

variable (S : LatticeSystem σ) {h : σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ}
  (hh : S.bandFrame.IsGapped h)

/-- The multiplier of a gapped field on the space of a system. -/
def fieldOp : S.space →L[ℂ] S.space :=
  ⟨{ toFun := fun v => S.toSpace (σ.mulOp hh.symbol (S.frame v))
     map_add' := fun v w => by simp [toSpace_add]
     map_smul' := fun c v => by simp [toSpace_smul] },
    S.continuous_toSpace.comp ((σ.mulOp hh.symbol).continuous.comp S.frame.continuous)⟩

/-- The multiplier of a gapped field read in the frame. -/
lemma frame_fieldOp (v : S.space) :
    S.frame (fieldOp S hh v) = σ.mulOp hh.symbol (S.frame v) := by
  show S.frame (S.toSpace _) = _
  rw [S.frame_toSpace, S.projOp_eq, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp S.projMatrix hh.symbol hh.symbol fun χ => (hh.odd.proj_mul χ).symm]

/-- A field on the band vanishes outside it. -/
lemma mulOp_projOp (f : σ.LatticeSpace S.rank) :
    σ.mulOp hh.symbol (S.projOp f) = σ.mulOp hh.symbol f := by
  rw [S.projOp_eq, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp hh.symbol S.projMatrix hh.symbol fun χ => (hh.odd.mul_proj χ).symm]

/-- The multiplier of a gapped field is bijective on the space. -/
lemma bijective_fieldOp : Function.Bijective (fieldOp S hh) := by
  obtain ⟨J, hJ⟩ := hh.exists_inverse_symbol
  have h1 : ∀ f, σ.mulOp J (σ.mulOp hh.symbol f) = σ.mulOp S.projMatrix f :=
    DFunLike.congr_fun (σ.mulOp_comp J hh.symbol S.projMatrix fun χ => (hJ χ).2.1.symm)
  have h2 : ∀ f, σ.mulOp hh.symbol (σ.mulOp J f) = σ.mulOp S.projMatrix f :=
    DFunLike.congr_fun (σ.mulOp_comp hh.symbol J S.projMatrix fun χ => (hJ χ).2.2.symm)
  refine ⟨fun v w hvw => S.frame.injective ?_, fun w => ?_⟩
  · have e := congrArg (fun u => σ.mulOp J (S.frame u)) hvw
    simpa only [frame_fieldOp, h1, ← S.projOp_eq, S.projOp_frame] using e
  · refine ⟨S.toSpace (σ.mulOp J (S.frame w)), S.frame.injective ?_⟩
    rw [frame_fieldOp, S.frame_toSpace, mulOp_projOp S hh, h2, ← S.projOp_eq, S.projOp_frame]

/-- The multiplier of a gapped field moves past the representation by the sign `c`. -/
lemma rep_fieldOp (e : σ.extension.carrier) (v : S.space) :
    S.rep e (fieldOp S hh v) =
      ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) • fieldOp S hh (S.rep e v) := by
  set g := σ.extension.ext.rightHom e
  refine S.frame.injective ?_
  rw [map_smul, frame_fieldOp]
  have hv : ∀ u, S.frame (S.rep e u) = σ.symbolOp g (S.repMatrix e) (S.frame u) := fun u => by
    rw [← S.inFrame_rep, S.toSpace_frame]
  rw [hv, hv, frame_fieldOp]
  let L : C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) :=
    ⟨fun χ => h (σ.momentumAct g χ) * S.repMatrix e χ,
      (hh.symbol.continuous.comp (σ.momentumAct g).continuous).matrix_mul
        (S.repMatrix e).continuous⟩
  have h1 := σ.symbolOp_comp g 1 (S.repMatrix e) hh.symbol (sgn (σ.hamiltonian g) • L)
    (fun χ => by
      rw [σ.momentumAct_one]
      exact (hh.odd.equiv e χ).symm) (S.frame v)
  have h2 := σ.symbolOp_comp 1 g hh.symbol (S.repMatrix e) L (fun χ => by
      simp only [LatticeSymmetry.anti, map_one, show decide ((1 : ℤˣ) = -1) = false from rfl,
        FreeFermion.cj_false]
      rfl) (S.frame v)
  rw [mul_one, σ.symbolOp_one] at h1
  rw [one_mul, σ.symbolOp_one] at h2
  rw [h1, h2]
  simp only [LatticeSymmetry.symbolOp]
  rw [show (sgn (σ.hamiltonian g) • L).comp (σ.momentumAct g⁻¹) =
    sgn (σ.hamiltonian g) • L.comp (σ.momentumAct g⁻¹) from rfl, σ.mulOp_smul]
  rfl

/-- The Hamiltonian of a gapped field on the band of a system. -/
def ofField : S.Hamiltonian where
  op := fieldOp S hh
  isSymmetric v w := by
    show ⟪fieldOp S hh v, w⟫_ℂ = ⟪v, fieldOp S hh w⟫_ℂ
    rw [← S.frame.inner_map_map, ← S.frame.inner_map_map v, frame_fieldOp, frame_fieldOp,
      ← ContinuousLinearMap.adjoint_inner_left,
      σ.adjoint_mulOp hh.symbol hh.symbol fun χ => (hh.herm χ).eq.symm]
  isUnit := ContinuousLinearMap.isUnit_iff_bijective.2 (bijective_fieldOp S hh)
  rep_comm := rep_fieldOp S hh
  symbol := by
    refine ⟨⟨fun χ => LinearMap.toContinuousLinearMap (toEuclideanLin (hh.symbol χ)),
      (LinearMap.continuous_of_finiteDimensional
        ((toEuclideanLin (𝕜 := ℂ) (m := Fin S.rank) (n := Fin S.rank)).trans
          LinearMap.toContinuousLinearMap).toLinearMap).comp hh.symbol.continuous⟩, ?_⟩
    have h := σ.hasBlochSymbol_symbolOp 1 hh.symbol
    simp only [LatticeSymmetry.anti, map_one,
      show decide ((1 : ℤˣ) = -1) = false from rfl] at h
    refine (?_ : S.inFrame (fieldOp S hh) = σ.symbolOp 1 hh.symbol) ▸ h
    funext f
    rw [inFrame_apply, frame_fieldOp, S.frame_toSpace, mulOp_projOp S hh, σ.symbolOp_one]

/-- The Hamiltonian of the field of a Hamiltonian is the Hamiltonian. -/
lemma ofField_field (H : S.Hamiltonian) {h : σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    (hh : S.bandFrame.IsGapped h) (e : ∀ χ, h χ = H.field χ) : ofField S hh = H := by
  have hop : fieldOp S hh = H.op := ContinuousLinearMap.ext fun v => S.frame.injective (by
    rw [frame_fieldOp, show hh.symbol = H.field from ContinuousMap.ext e, ← H.inFrame_op,
      S.toSpace_frame])
  cases H
  cases hop
  rfl

/-- A jointly continuous family of gapped fields gives a norm-continuous family of
Hamiltonians. -/
lemma continuous_ofField_op {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {a : X → σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    (ha : ∀ t, S.bandFrame.IsGapped (a t))
    (hc : Continuous fun p : X × σ.twist.space => a p.1 p.2) :
    Continuous fun t => (ofField S (ha t)).op := by
  have hm := (σ.continuous_mulOp_iff (K := fun t => (ha t).symbol)).2 hc
  refine continuous_iff_continuousAt.2 fun t => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.1 (hm.tendsto t))
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [← S.frame.norm_map, ← S.frame.norm_map v, _root_.sub_apply, map_sub]
  show ‖S.frame (fieldOp S (ha s) v) - S.frame (fieldOp S (ha t) v)‖ ≤ _
  rw [frame_fieldOp, frame_fieldOp]
  exact (σ.mulOp (ha s).symbol - σ.mulOp (ha t).symbol).le_opNorm _

/-- The Hamiltonian of a sign field squares to the identity. -/
lemma ofField_op_op {A : σ.twist.space → Matrix (Fin S.rank) (Fin S.rank) ℂ}
    (hA : S.bandFrame.IsSign A) (v : S.space) :
    (ofField S hA.isGapped).op ((ofField S hA.isGapped).op v) = v := by
  refine S.frame.injective ?_
  show S.frame (fieldOp S _ (fieldOp S _ v)) = _
  rw [frame_fieldOp, frame_fieldOp, ← ContinuousLinearMap.comp_apply,
    σ.mulOp_comp hA.isGapped.symbol hA.isGapped.symbol S.projMatrix fun χ => (hA.sq χ).symm,
    ← S.projOp_eq, S.projOp_frame]

variable {S}

/-- **Spectral flattening**: an admissible Hamiltonian is joined by a norm-continuous path of
admissible Hamiltonians on its system to one that squares to the identity, the one whose field is
the sign of its own. -/
theorem exists_path_involution (H : S.Hamiltonian) :
    ∃ a : unitInterval → S.Hamiltonian, Continuous (fun t => (a t).op) ∧ a 0 = H ∧
      (∀ v, (a 1).op ((a 1).op v) = v) ∧ ∀ χ, (a 1).field χ = H.sign χ := by
  have hg := H.isGapped_field
  have hS := H.isSign_sign
  refine ⟨fun t => ofField S (hg.isGapped_segment t), continuous_ofField_op S _ ?_,
    ofField_field S H _ fun χ => by simp, fun v => ?_, fun χ => ?_⟩
  · have hr : Continuous fun p : unitInterval × σ.twist.space => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub hr).smul (hg.odd.continuous.comp continuous_snd)).add
      (hr.smul (hS.odd.continuous.comp continuous_snd))
  all_goals
    have e1 : ofField S (hg.isGapped_segment 1) = ofField S hS.isGapped := by
      congr 1
      funext x
      simp [Hamiltonian.sign]
    simp only [e1]
  · exact ofField_op_op S hS v
  · refine DFunLike.congr_fun (σ.mulOp_injective (a₁ := (ofField S hS.isGapped).field)
      (a₂ := hS.isGapped.symbol) (ContinuousLinearMap.ext fun f => ?_)) χ
    rw [← (ofField S hS.isGapped).inFrame_op]
    show S.frame (fieldOp S _ _) = _
    rw [frame_fieldOp, S.frame_toSpace, mulOp_projOp S]

end Field

/-- Every gapped system is homotopic on its own system to one whose Hamiltonian squares to the
identity. -/
theorem crystallineSystem_exists_homotopic_involution (P : GappedSystem σ) :
    ∃ H : P.system.Hamiltonian, P.Homotopic ⟨P.system, H⟩ ∧ ∀ v, H.op (H.op v) = v := by
  obtain ⟨a, ha, h0, h1, -⟩ := exists_path_involution P.hamiltonian
  exact ⟨a 1, ⟨P.system, a, ha, by rw [h0], rfl⟩, h1⟩

/-- Every pair is homotopic on its own system to one whose two Hamiltonians square to the
identity. -/
theorem insulatorPair_exists_homotopic_involution (P : InsulatorPair σ) :
    ∃ H K : P.system.Hamiltonian, P.Homotopic ⟨P.system, P.isFree, H, K⟩ ∧
      (∀ v, H.op (H.op v) = v) ∧ ∀ v, K.op (K.op v) = v := by
  obtain ⟨a, ha, h0, h1, -⟩ := exists_path_involution P.first
  obtain ⟨b, hb, k0, k1, -⟩ := exists_path_involution P.second
  exact ⟨a 1, b 1, ⟨P.system, P.isFree, a, b, ha, hb, by rw [h0, k0], rfl⟩, h1, k1⟩

/-- The pair with its Hamiltonians exchanged has the negative phase, for any two Hamiltonians. -/
theorem phases_mk_add_mk_swap (P : InsulatorPair σ) :
    TopologicalPhases.mk P + TopologicalPhases.mk ⟨P.system, P.isFree, P.second, P.first⟩ = 0 := by
  obtain ⟨Φ, hΦ⟩ := TopologicalPhases.exists_addEquiv_karoubiK (σ := σ)
  refine Φ.injective ?_
  have h2 : (⟨P.system, P.isFree, P.second, P.first⟩ : InsulatorPair σ).IsBlochTransform
      ⟨P.bandTriple.toTwistedBundle, P.bandTriple.second, P.bandTriple.first⟩ :=
    InsulatorPair.isBlochTransform_bandTriple ⟨P.system, P.isFree, P.second, P.first⟩
  rw [map_add, map_zero, hΦ _ _ (InsulatorPair.isBlochTransform_bandTriple P), hΦ _ _ h2,
    KaroubiK.mk_swap, add_neg_cancel]

end FurtherTheory.BandInsulator

end
