/-
Starting the curves of the plaquettes elsewhere.
-/
import Canon.LatticeConjectures.Pointed
import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Existence
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Column

/-!
# The point at which a curve starts

A curve of plaquette curves may be started at any of its middle points, and then runs one way or
the other. For a pointed theory the string operators on admissible configurations see this only
in the sense of the string: the flux of the plaquette changes at most its sign, the string of `s`
then does what that of the dual of `s` did, and the plaquette operator is the same.

## Main definitions

* `LatticeConjectures.PlaquetteCurves.restart`: the same curves with other starts.

## Main results

* `LatticeConjectures.PlaquetteCurves.plaquetteOp_restart`: the plaquette operators agree on
  admissible vectors.
* `LatticeConjectures.PlaquetteCurves.groundSpace_restart`: the ground space is the same.
-/

namespace LatticeConjectures.PlaquetteCurves

open FusionTheory CombinatorialMapB

universe u

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)

/-- Going on along curves is symmetric: every curve comes back. -/
theorem exists_iterate_next_symm {x y : Γ.SidePoint L.mid L.corner}
    (h : ∃ n, L.next^[n] x = y) : ∃ n, L.next^[n] y = x := by
  obtain ⟨n, rfl⟩ := h
  have hinj : Function.Injective L.next := L.isCurveFamily.next_injective
  obtain ⟨q, hq, hqs⟩ := Function.mem_periodicPts.1 (hinj.mem_periodicPts x)
  obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  refine ⟨n * q, ?_⟩
  rw [← Function.iterate_add_apply, show n * q + n = (q + 1) * n by ring]
  exact Function.IsPeriodicPt.mul_const hqs n

/-- A curve run backwards passes the other ends of its chords. -/
theorem exists_iterate_next_chord {x y : Γ.SidePoint L.mid L.corner}
    (h : ∃ n, L.next^[n] x = y) : ∃ n, L.next^[n] (L.chord y) = L.chord x := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨n, ?_⟩
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply L.next n x, Function.iterate_succ_apply' L.next n _, ih]
    simp only [PlaquetteCurves.next, L.chord_chord, joinPoint_joinPoint]

variable (start' : P → Γ.SidePoint L.mid L.corner)

/-- The new start of the curve of `p` is met going along it, or going against it. -/
abbrev IsOnCurve : Prop :=
  ∀ p, ∃ n, L.next^[n] (L.start p) = start' p ∨ L.next^[n] (L.start p) = L.chord (start' p)

variable {start'}

/-- From a start that is met going along a curve one meets the same points. -/
theorem exists_iterate_next_iff {p : P} (h : ∃ n, L.next^[n] (L.start p) = start' p)
    (x : Γ.SidePoint L.mid L.corner) :
    (∃ m, L.next^[m] (start' p) = x) ↔ ∃ m, L.next^[m] (L.start p) = x := by
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, hm⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := h
    exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩
  · obtain ⟨n, hn⟩ := L.exists_iterate_next_symm h
    exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩

/-- From a start that is met going against a curve one meets the other ends of its chords. -/
theorem exists_iterate_next_iff_chord {p : P}
    (h : ∃ n, L.next^[n] (L.start p) = L.chord (start' p)) (x : Γ.SidePoint L.mid L.corner) :
    (∃ m, L.next^[m] (start' p) = x) ↔ ∃ m, L.next^[m] (L.start p) = L.chord x := by
  obtain ⟨n, hn⟩ := h
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := L.exists_iterate_next_symm (L.exists_iterate_next_chord hx)
    exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := L.exists_iterate_next_symm ⟨n, hn⟩
    have hy : ∃ j, L.next^[j] (L.chord (start' p)) = L.chord x :=
      ⟨m + k, by rw [Function.iterate_add_apply, hk, hm]⟩
    obtain ⟨j, hj⟩ := L.exists_iterate_next_symm (L.exists_iterate_next_chord hy)
    simp only [L.chord_chord] at hj
    exact ⟨j, hj⟩

/-- The same curves, started at the points `start'`. -/
def restart (start' : P → Γ.SidePoint L.mid L.corner) (hmid : ∀ p, (start' p).2.1 = false)
    (hon : L.IsOnCurve start') : PlaquetteCurves Γ P :=
  { L with
    start := start'
    start_mid := hmid
    cover := fun x => by
      refine (existsUnique_congr fun p => ?_).2 (L.cover x)
      obtain ⟨n, hn | hn⟩ := hon p <;> simp only [exists_or]
      · exact or_congr (L.exists_iterate_next_iff ⟨n, hn⟩ _) (L.exists_iterate_next_iff ⟨n, hn⟩ _)
      · refine (or_congr (L.exists_iterate_next_iff_chord ⟨n, hn⟩ _)
          (L.exists_iterate_next_iff_chord ⟨n, hn⟩ _)).trans ?_
        rw [L.chord_chord, or_comm]
        rfl }

variable (hmid : ∀ p, (start' p).2.1 = false) (hon : L.IsOnCurve start')

/-- The flux of a plaquette sees of its start only the sense of the curve. -/
theorem flux_restart : ∃ ε : P → ℤ, (∀ p, ε p = 1 ∨ ε p = -1) ∧
    ∀ p, (L.restart start' hmid hon).flux p = fun x => ε p * L.flux p x := by
  classical
  refine ⟨fun p => if ∃ n, L.next^[n] (L.start p) = start' p then 1 else -1,
    fun p => by beta_reduce; split_ifs <;> simp, fun p => funext fun x => ?_⟩
  beta_reduce
  split_ifs with h
  · rw [one_mul]
    simp only [flux, EntersAt]
    congr 2 <;> exact propext (L.exists_iterate_next_iff h _)
  · obtain ⟨n, hn⟩ := hon p
    have h' : ∃ n, L.next^[n] (L.start p) = L.chord (start' p) :=
      ⟨n, hn.resolve_left fun hn' => h ⟨n, hn'⟩⟩
    rw [neg_one_mul]
    simp only [flux, neg_sub]
    simp only [EntersAt]
    congr 2
    · exact propext ((L.exists_iterate_next_iff_chord h' _).trans <|
        Iff.of_eq <| congrArg (fun y => ∃ m, L.next^[m] (L.start p) = y) (L.chord_chord x))
    · exact propext (L.exists_iterate_next_iff_chord h' _)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding) (hT : IsPointed T)
  (b : {dir : E → D // Γ.IsBranching dir})

include hT

/-- For a pointed theory the plaquette operators agree on admissible vectors wherever the curves
start. -/
theorem plaquetteOp_restart (p : P) {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hw : ∀ v, T.vertexProj Γ b v w = w) :
    (L.restart start' hmid hon).plaquetteOp T B b p w = L.plaquetteOp T B b p w := by
  classical
  obtain ⟨K⟩ := nonempty_pointedLift B hT
  obtain ⟨ε, hε, hflux⟩ := L.flux_restart hmid hon
  choose r hr hroot using fun v =>
    (CombinatorialMapB.IsBranching.existsUnique_isRoot b.2 L.trivalent v).exists
  have hsq : ε p * ε p = 1 := by rcases hε p with h | h <;> simp [h]
  -- a string of `x` does what the string of `ε p • x` did
  have hcol : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ x,
      (L.restart start' hmid hon).loopOp T B b p (K.proj x) (EuclideanSpace.single c 1) =
        L.loopOp T B b p (K.proj (ε p • x)) (EuclideanSpace.single c 1) := by
    intro c hc x
    obtain ⟨lam, hlam⟩ := K.exists_liftsTo b L.trivalent hc
    obtain ⟨c₁, h₁, e₁⟩ :=
      K.loopOp_column (L.restart start' hmid hon) b hr hroot p x c lam hlam
    obtain ⟨c₂, h₂, e₂⟩ := K.loopOp_column L b hr hroot p (ε p • x) c lam hlam
    have hedge : ∀ e, edgeChain Γ b.1 ((L.restart start' hmid hon).flux p) e =
        ε p * edgeChain Γ b.1 (L.flux p) e := fun e => by
      simp only [hflux, edgeChain, chainOf, Finset.mul_sum, mul_ite, mul_zero]
      rfl
    have hribbon : ∀ e, ribbonRow Γ r b.1 ((L.restart start' hmid hon).flux p) e =
        ε p * ribbonRow Γ r b.1 (L.flux p) e := fun e => by
      simp only [hflux, ribbonRow, fluxPotential, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rfl
    have htop : ∀ e, topRow Γ r b.1 ((L.restart start' hmid hon).flux p) e =
        ε p * topRow Γ r b.1 (L.flux p) e := fun e => by
      simp only [hflux, topRow, topFluxPotential, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero,
        mul_assoc]
      rfl
    have hbd : (L.restart start' hmid hon).chainBoundary b.1 (Pi.single p x) =
        L.chainBoundary b.1 (Pi.single p (ε p • x)) := by
      funext e
      simp only [chainBoundary_apply, PhaseForm.boundary_single, hedge]
      rw [smul_smul, mul_comm]
    have hph : K.plaquettePhase (L.restart start' hmid hon) b.1 r (Pi.single p x) lam =
        K.plaquettePhase L b.1 r (Pi.single p (ε p • x)) lam := by
      rw [PointedLift.plaquettePhase, PointedLift.plaquettePhase, hbd]
      congr 2
      have heval : ∀ (u : E → ℤ) (z : E → Additive M →₀ ℤ),
          PhaseForm.evalForm (fun e => ε p * u e) z = ε p • PhaseForm.evalForm u z := fun u z => by
        simp only [PhaseForm.evalForm, Finset.smul_sum, smul_smul]
      have hpair : ∑ e, (ε p * topRow Γ r b.1 (L.flux p) e) *
            (ε p * edgeChain Γ b.1 (L.flux p) e) =
          ∑ e, topRow Γ r b.1 (L.flux p) e * edgeChain Γ b.1 (L.flux p) e :=
        Finset.sum_congr rfl fun e _ => by rw [mul_mul_mul_comm, hsq, one_mul]
      simp only [PhaseForm.phase_single, PhaseForm.pairing, hedge, funext hribbon, funext htop,
        hpair, heval, map_zsmul, AddMonoidHom.zsmul_apply]
      rw [smul_smul (ε p), hsq, one_smul]
    rw [e₁, e₂, hph, (K.config_eq_iff b.2 c₁ c₂).2 fun e => by rw [h₁.1, h₂.1, hbd]]
  have hsum : w = ∑ c, w.ofLp c • EuclideanSpace.single c (1 : ℂ) := by
    refine PiLp.ext fun d => ?_
    simp [Pi.single_apply]
  have hloop : ∀ x, (L.restart start' hmid hon).loopOp T B b p (K.proj x) w =
      L.loopOp T B b p (K.proj (ε p • x)) w := fun x => by
    rw [hsum]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · rw [hcol c hc x]
    · obtain ⟨v, hv⟩ := not_forall.1 hc
      have h0 := congrFun (congrArg WithLp.ofLp (hw v)) c
      simp only [FusionTheory.vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal,
        if_neg hv, zero_mul] at h0
      simp [← h0]
  simp only [plaquetteOp, smul_apply, sum_apply]
  congr 1
  rcases hε p with h | h
  · refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨x, rfl⟩ := K.proj_surjective s
    rw [hloop, h, one_smul]
  · refine Fintype.sum_equiv (Function.Involutive.toPerm T.dual (FusionTheory.dual_dual T)) _ _
      fun s => ?_
    obtain ⟨x, rfl⟩ := K.proj_surjective s
    rw [hloop, h, neg_one_smul, K.proj_neg]
    simp only [K.qdim_eq_one]
    rfl

/-- For a pointed theory the ground space is the same wherever the curves start. -/
theorem groundSpace_restart :
    (L.restart start' hmid hon).groundSpace T B b = L.groundSpace T B b := by
  ext w
  simp only [groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe]
  exact and_congr_right fun hw => forall_congr' fun p => by
    rw [L.plaquetteOp_restart hmid hon B hT b p hw]

end LatticeConjectures.PlaquetteCurves
