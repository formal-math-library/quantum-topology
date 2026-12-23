import Canon.Lemmas.BandInsulator.MovingBand
import Canon.Lemmas.FurtherTheory.BandInsulator.FieldHamiltonian
import Canon.Lemmas.FurtherTheory.BandInsulator.StableEquivalence

/-!
# Paths along which the representation moves

A path of gapped systems on one Hilbert space may move the representation of the symmetry group
together with the Hamiltonian. Its ends have one phase, because the symmetry group is finite modulo
the translations.

## Main results

* `FurtherTheory.BandInsulator.phase_mk_eq_of_moving`: the ends of such a path have one phase.
-/

noncomputable section

open AltlandZirnbauer KTheory Matrix
open scoped InnerProductSpace

namespace FurtherTheory.BandInsulator

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- A representation of the symmetry group on the Hilbert space of a system, with the translations
of the system and a continuous Bloch symbol for every element. -/
structure Representation (S : LatticeSystem σ) where
  /-- The operators. -/
  rep : σ.extension.carrier →* (S.space →L[ℝ] S.space)
  /-- The circle acts by scalars. -/
  rep_inl : ∀ (z : Circle) (v : S.space), rep (σ.extension.ext.inl z) v = (z : ℂ) • v
  /-- The operators are unitary or antiunitary. -/
  rep_inner : ∀ (e : σ.extension.carrier) (v w : S.space), inner ℂ (rep e v) (rep e w) =
    signConj (σ.antiunitary (σ.extension.ext.rightHom e)) (inner ℂ v w)
  /-- The translations are those of the system. -/
  rep_splitting : ∀ n, rep (σ.splitting n) = S.rep (σ.splitting n)
  /-- The symbols are continuous. -/
  rep_symbol : ∀ e : σ.extension.carrier, ∃ U,
    σ.HasBlochSymbol (σ.extension.ext.rightHom e) (S.inFrame (rep e)) U

variable {S : LatticeSystem σ}

/-- The system with another representation. -/
abbrev Representation.system (r : Representation S) : LatticeSystem σ :=
  { S with
    rep := r.rep
    rep_inl := r.rep_inl
    rep_inner := r.rep_inner
    frame_translation := fun n l v => by rw [r.rep_splitting, S.frame_translation]
    rep_symbol := r.rep_symbol }

/-- Vectors read in a system are not longer. -/
lemma norm_toSpace_le (f : σ.LatticeSpace S.rank) : ‖S.toSpace f‖ ≤ ‖f‖ := by
  have h : ‖S.toSpace f‖ * ‖S.toSpace f‖ ≤ ‖f‖ * ‖S.toSpace f‖ :=
    calc _ = ‖⟪f, S.frame (S.toSpace f)⟫_ℂ‖ := by
          rw [S.frame_toSpace, ← S.inner_toSpace, inner_self_eq_norm_sq_to_K]
          simp [sq]
      _ ≤ _ := by
          rw [← S.frame.norm_map (S.toSpace f)]
          exact norm_inner_le_norm _ _
  nlinarith [norm_nonneg f, norm_nonneg (S.toSpace f)]

/-- A norm-continuous family of operators has a jointly continuous family of symbols. -/
theorem continuous_symbol {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {A : X → S.space →L[ℝ] S.space} (hA : Continuous A) {g : σ.sym}
    {K : X → C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ)}
    (hK : ∀ t f, S.frame (A t (S.toSpace f)) = σ.symbolOp g (K t) f) :
    Continuous fun p : X × σ.Torus => K p.1 p.2 := by
  have h : Continuous fun p : X × σ.Torus => K p.1 (σ.momentumAct g⁻¹ p.2) := by
    refine (σ.continuous_mulOp_iff (K := fun t => (K t).comp (σ.momentumAct g⁻¹))).1
      (continuous_iff_continuousAt.2 fun t => ?_)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 (hA.tendsto t))
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    obtain ⟨f, rfl⟩ : ∃ a, σ.twistOp g a = f :=
      ⟨σ.twistOp g⁻¹ f, by rw [σ.twistOp_twistOp, mul_inv_cancel, σ.twistOp_one]⟩
    have hs : ∀ t, σ.mulOp ((K t).comp (σ.momentumAct g⁻¹)) (σ.twistOp g f) =
        S.frame (A t (S.toSpace f)) := fun t => (hK t f).symm
    rw [_root_.sub_apply, hs, hs, ← map_sub, S.frame.norm_map, ← _root_.sub_apply, σ.norm_twistOp]
    exact (A s - A t).le_of_opNorm_le_of_le le_rfl (norm_toSpace_le f)
  refine (h.comp (continuous_fst.prodMk ((σ.momentumAct g).continuous.comp continuous_snd))).congr
    fun p => ?_
  simp only [Function.comp_apply, ← σ.momentumAct_mul, inv_mul_cancel, σ.momentumAct_one]

/-- The band of a system with another representation. -/
def Representation.band (r : Representation S) : BandFrame σ.twist (Fin S.rank) :=
  r.system.bandFrame

/-- **A path may move the representation.** Two gapped systems have one phase if a norm-continuous
path of representations and Hamiltonians on one Hilbert space joins them. -/
theorem phase_mk_eq_of_moving {r : unitInterval → Representation S}
    (hr : ∀ e, Continuous fun t => (r t).rep e) {A : unitInterval → S.space →L[ℂ] S.space}
    (hA : Continuous A) (H : ∀ t, (r t).system.Hamiltonian) (hH : ∀ t, (H t).op = A t) :
    PhaseGroup.mk ⟨(r 0).system, H 0⟩ = PhaseGroup.mk ⟨(r 1).system, H 1⟩ := by
  have hU : ∀ e, Continuous fun p : unitInterval × σ.twist.space => (r p.1).band.U e p.2 :=
    fun e => continuous_symbol (K := fun t => (r t).system.repMatrix e) (hr e)
      fun t => (r t).system.inFrame_rep e
  let h : unitInterval → C(σ.Torus, Matrix (Fin S.rank) (Fin S.rank) ℂ) := fun t => (H t).field
  have hf : Continuous fun p : unitInterval × σ.Torus => h p.1 p.2 :=
    continuous_symbol (A := fun t => (A t).restrictScalars ℝ) (g := 1)
      ((ContinuousLinearMap.continuous_restrictScalars ℝ).comp hA)
      fun t f => by
        rw [σ.symbolOp_one, ← (H t).inFrame_op, hH]
        rfl
  have hg : ∀ t, (r t).band.IsGapped (h t) := fun t => (H t).isGapped_field
  have hF : Continuous fun p : unitInterval × σ.twist.space =>
      (r p.1).band.flatField (h p.1) p.2 := by
    have hP : Continuous fun p : unitInterval × σ.Torus => S.projMatrix p.2 :=
      S.projMatrix.continuous.comp continuous_snd
    exact (FreeFermion.continuous_flat_comp (hf.add (continuous_const.sub hP))
      (fun p => (hg p.1).isHermitian_add p.2) fun p => (hg p.1).unit p.2).matrix_mul hP
  obtain ⟨R, R', hR, hR', hl, hr, ha⟩ := BandFrame.exists_conj_of_moving hU hF
    (fun t => (hg t).isSign_flatField.odd) fun t => (hg t).flatField_sq
  have hi : ∀ χ, FreeFermion.RangeInverse ((r 0).band.P χ) ((r 1).band.P χ) (R χ) (R' χ) := fun χ =>
    ⟨(r 0).band.herm χ, (r 1).band.herm χ, (r 0).band.idem χ, (r 1).band.idem χ, hR.proj_mul χ,
      hR.mul_proj χ, hR'.proj_mul χ, hR'.mul_proj χ, hl χ, hr χ⟩
  obtain ⟨Z, hZ⟩ := exists_subsingleton_space σ
  have e : (⟨(r 0).system, flatten (H 0)⟩ : GappedSystem σ).IsDirectSum
      ⟨(r 1).system, flatten (H 1)⟩ Z := by
    refine isDirectSum_of_isometry hZ ⟨hR.polar hi, fun χ => ?_⟩
      (fun χ => (hi χ).conjTranspose_mul_polar) fun χ => (hi χ).polar_mul_conjTranspose
    have hE : ∀ t, (flatten (H t)).field χ = (r t).band.flatField (h t) χ := fun t =>
      field_ofField (hg t).isSign_flatField.isGapped χ
    refine (congrArg (_ * ·) (hE 0)).trans (Eq.trans ?_ (congrArg (· * _) (hE 1)).symm)
    exact (BandFrame.polar_comm (hg 0).isSign_flatField.odd (hg 1).isSign_flatField.odd
      (hg 0).isHermitian_flatField (hg 1).isHermitian_flatField ha χ).symm
  rw [phase_mk_eq_of_homotopic (homotopic_flatten (H 0)), phase_mk_sum e,
    phase_mk_eq_of_homotopic (homotopic_flatten (H 1)),
    ← phase_mk_sum (isDirectSum_self hZ _)]

end FurtherTheory.BandInsulator

end
