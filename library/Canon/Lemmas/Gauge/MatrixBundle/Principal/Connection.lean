/-
Connections by local forms are connections on the principal bundle.
-/
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.MatrixBundle.Principal.Basic
import Canon.Lemmas.Manifold.DifferentialForm.TangentFunction

/-!
# Connections of a bundle by transition functions

Let the transition functions of `P` present the smooth principal `K`-bundle `B` by the sections
`s i`.  Pulling a connection `Θ` on `B` back by the sections gives the local forms of a connection
on `P`, and every connection on `P` comes from exactly one connection on `B`.

## Main definition

* `Gauge.MatrixBundle.Connection.Reads`: the local forms are the pull-backs of the connection.

## Main results

* `Gauge.MatrixBundle.existsUnique_reads`: a connection on the principal bundle gives one connection
  by local forms.
* `Gauge.MatrixBundle.Connection.existsUnique_isConnection`: every connection by local forms comes
  from exactly one connection on the principal bundle.
-/

open Bundle MulOpposite Set Filter Function LieGroup
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u w uM uK

namespace Gauge.MatrixBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type uK} [TopologicalSpace K] [ChartedSpace F K] [Group K] [LieGroup 𝓘(ℝ, F) ∞ K]
  [CompactSpace K] [T2Space K]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {ι : K →* 𝔸} {P : MatrixBundle.{w} I M (MonoidHom.mrange ι)}
  {B : PrincipalBundle.{u} K M} [ChartedSpace H' B.E] [IsManifold I' ∞ B.E] {s : P.ι → M → B.E}
  {hB : B.IsSmooth I 𝓘(ℝ, F) I'} {Θ : ∀ p : B.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K}

/-- A connection on a moved map, read in a representation. -/
theorem repDeriv_apply_smul (hι : Continuous ι) (hΘ : B.IsConnection 𝓘(ℝ, F) I' hB Θ)
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {J : ModelWithCorners ℝ E'' H''} {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
    {r : N → B.E} {h : N → K} {y : N} (hr : MDifferentiableAt J I' r y)
    (hh : MDifferentiableAt J 𝓘(ℝ, F) h y) (v : TangentSpace J y) :
    repDeriv (E := F) ι (Θ (op (h y) • r y) (mfderiv J I' (fun z => op (h z) • r z) y v)) =
      ι (h y)⁻¹ * repDeriv (E := F) ι (Θ (r y) (mfderiv J I' r y v)) * ι (h y) +
        ι (h y)⁻¹ * @id 𝔸 (mfderiv J 𝓘(ℝ, 𝔸) (fun z => ι (h z)) y v) := by
  have h1 := hΘ.apply_mfderiv_smul hr hh v
  have h2 := mfderiv_comp_apply_of_eq (g := fun z : K => (h y)⁻¹ * z) (f := h) y
    ((contMDiff_mul_left (I := 𝓘(ℝ, F)) (n := ∞)).mdifferentiableAt (by simp)) hh rfl v
  refine (congrArg (repDeriv (E := F) ι) h1).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · refine (repDeriv_adjoint hι _ _).trans ?_
    rw [inv_inv]
  · rw [mfderiv_rep_comp hι hh, id, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    exact congrArg (repDeriv (E := F) ι) h2.symm

/-- The local forms of the connection `A` are the connection `Θ` of the principal bundle, pulled
back by the sections and read in the representation. -/
def Connection.Reads (A : P.Connection) (I' : ModelWithCorners ℝ E' H') (s : P.ι → M → B.E)
    (Θ : ∀ p : B.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K) : Prop :=
  ∀ i, ∀ x ∈ P.baseSet i, ∀ v : TangentSpace I x,
    A.form i x ![v] = repDeriv (E := F) ι (Θ (s i x) (mfderiv I I' (s i) x v))

open Classical in
/-- **A connection on the principal bundle is a connection by local forms**, exactly one. -/
theorem existsUnique_reads [FiniteDimensional ℝ E] (hι : Continuous ι) (hinj : Injective ι)
    (hs : P.Presents I' ι B s) (hΘ : B.IsConnection 𝓘(ℝ, F) I' hB Θ) :
    ∃! A : P.Connection, A.Reads I' s Θ := by
  have hsd (i : P.ι) {x : M} (hx : x ∈ P.baseSet i) : MDifferentiableAt I I' (s i) x :=
    ((hs.contMDiffOn i).contMDiffAt ((P.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)
  let a (i : P.ι) (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 :=
    if x ∈ P.baseSet i then
      .ofSubsingleton ℝ E 𝔸 (0 : Fin 1) ((repDeriv (E := F) ι ∘L
        (Θ (s i x) : E' →L[ℝ] F)) ∘L (mfderiv I I' (s i) x : E →L[ℝ] E')) else 0
  have ha (i : P.ι) {x : M} (hx : x ∈ P.baseSet i) (v : TangentSpace I x) :
      a i x ![v] = repDeriv (E := F) ι (Θ (s i x) (mfderiv I I' (s i) x v)) := by
    exact congrArg (fun L : E [⋀^Fin 1]→L[ℝ] 𝔸 => L ![v]) (if_pos hx)
  refine ⟨⟨a, fun i => ?_, fun i x hx v => ?_, fun i x hx => if_neg hx, fun i j x hx v => ?_⟩,
    fun i x hx v => ha i hx v, fun A hA => ?_⟩
  · refine (Manifold.contMDiffOn_tangentBundle_iff (P.isOpen_baseSet i) (a i)).1 ?_
    have h1 := (hs.contMDiffOn i).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
      (P.isOpen_baseSet i).uniqueMDiffOn
    refine ((repDeriv (E := F) ι).contMDiff.comp_contMDiffOn
      (hΘ.contMDiff.comp_contMDiffOn h1)).congr fun v hv => ?_
    refine (ha i hv v.2).trans (congrArg (fun L : E →L[ℝ] E' => repDeriv (E := F) ι
      (Θ (s i v.1) (L v.2))) ?_)
    exact (mfderivWithin_of_isOpen (P.isOpen_baseSet i) hv).symm
  · rw [← range_repDeriv (E := F) hι hinj]
    have e : v = ![v 0] := funext fun k => by fin_cases k; rfl
    rw [e, ha i hx]
    exact mem_range_self _
  · have hg := contMDiffAt_groupTransition (F := F) hι hinj hx
    have ho := ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hx
    have h1 := repDeriv_apply_smul hι hΘ (hsd i hx.1) (hg.mdifferentiableAt (by simp)) v
    have h2 : s j =ᶠ[𝓝 x] fun z => op (P.groupTransition i j z) • s i z := by
      filter_upwards [ho] with z hz
      exact hs.eq_smul i j z hz _ (map_groupTransition hz)
    have h3 : P.transition i j =ᶠ[𝓝 x] fun z => ι (P.groupTransition i j z) := by
      filter_upwards [ho] with z hz
      exact (map_groupTransition hz).symm
    have h4 : ι (P.groupTransition i j x)⁻¹ = P.transition j i x := by
      rw [← map_groupTransition (P := P) ⟨hx.2, hx.1⟩]
      refine congrArg ι (inv_eq_of_mul_eq_one_left ?_)
      rw [groupTransition_mul hinj ⟨⟨hx.2, hx.1⟩, hx.2⟩, groupTransition_self hinj hx.2]
    rw [ha j hx.2, ha i hx.1]
    refine Eq.trans ?_ (h1.trans ?_)
    · rw [h2.mfderiv_eq]
      exact congrArg (repDeriv (E := F) ι) (PrincipalBundle.form_apply_congr Θ h2.self_of_nhds _)
    · rw [h4, map_groupTransition hx, h3.mfderiv_eq]
      rfl
  · have h1 : A.form = a := by
      funext i x
      by_cases hx : x ∈ P.baseSet i
      · ext v
        have e : v = ![v 0] := funext fun k => by fin_cases k; rfl
        rw [e, ha i hx, hA i x hx]
      · exact (A.form_eq_zero i x hx).trans (if_neg hx).symm
    obtain ⟨b, _, _, _, _⟩ := A
    subst h1
    rfl

/-- The connection form over a member of the cover, read in the representation: it is computed from
the local form of `A` and from the coordinate `τ` in the group. -/
def Connection.spread (A : P.Connection) (I' : ModelWithCorners ℝ E' H') (τ : B.E → K) (i : P.ι)
    (p : B.E) : E' →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 (ι (τ p)⁻¹) ∘L
    ((ContinuousLinearMap.mul ℝ 𝔸).flip (ι (τ p)) ∘L
      (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm (A.form i (B.proj p)) ∘L
        @id (E' →L[ℝ] E) (mfderiv I' I B.proj p) +
      @id (E' →L[ℝ] 𝔸) (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ q)) p))

omit [CompactSpace K] [T2Space K] [FiniteDimensional ℝ 𝔸] [IsManifold I' ∞ B.E] in
/-- The connection form over a member of the cover on a tangent vector. -/
theorem Connection.spread_apply (A : P.Connection) (τ : B.E → K) (i : P.ι) (p : B.E)
    (v : TangentSpace I' p) :
    A.spread I' τ i p v = ι (τ p)⁻¹ * (A.form i (B.proj p) ![mfderiv I' I B.proj p v] * ι (τ p) +
      @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ q)) p v)) := by
  have e : (fun _ : Fin 1 => (mfderiv I' I B.proj p v : E)) = ![mfderiv I' I B.proj p v] :=
    funext fun k => by fin_cases k; rfl
  exact congrArg (fun w : Fin 1 → E => ι (τ p)⁻¹ *
    (@id (E [⋀^Fin 1]→L[ℝ] 𝔸) (A.form i (B.proj p)) w * ι (τ p) +
      @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ q)) p v))) e

variable {A : P.Connection} {i j : P.ι} {τ τ' : B.E → K} {p : B.E}

omit [IsManifold I' ∞ B.E] in
/-- The coordinate in the group, read in the representation, is differentiable. -/
theorem mdifferentiableAt_rep_coord (hι : Continuous ι)
    (hτ : ContMDiffOn I' 𝓘(ℝ, F) ∞ τ (B.proj ⁻¹' P.baseSet i)) (hp : B.proj p ∈ P.baseSet i) :
    MDifferentiableAt I' 𝓘(ℝ, 𝔸) (fun q => ι (τ q)) p :=
  ((contMDiff_rep (E := F) hι).mdifferentiableAt (by simp)).comp p ((hτ.contMDiffAt
    (((P.isOpen_baseSet i).preimage B.continuous_proj).mem_nhds hp)).mdifferentiableAt (by simp))

/-- The connection forms over two members of the cover agree. -/
theorem Connection.spread_eq (hB : B.IsSmooth I 𝓘(ℝ, F) I') (hι : Continuous ι) (hinj : Injective ι)
    (hs : P.Presents I' ι B s)
    (hτs : ∀ p, B.proj p ∈ P.baseSet i → ∀ g, op g • s i (B.proj p) = p ↔ g = τ p)
    (hτ' : ContMDiffOn I' 𝓘(ℝ, F) ∞ τ' (B.proj ⁻¹' P.baseSet j))
    (hτs' : ∀ p, B.proj p ∈ P.baseSet j → ∀ g, op g • s j (B.proj p) = p ↔ g = τ' p)
    (hp : B.proj p ∈ P.baseSet i ∩ P.baseSet j) : A.spread I' τ i p = A.spread I' τ' j p := by
  have hpo := (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).preimage
    B.continuous_proj).mem_nhds hp
  have h1 : ∀ q, B.proj q ∈ P.baseSet i ∩ P.baseSet j →
      τ q = P.groupTransition i j (B.proj q) * τ' q := fun q hq => by
    refine ((hτs q hq.1 _).1 ?_).symm
    rw [op_mul, mul_smul, ← hs.eq_smul i j _ hq _ (map_groupTransition hq)]
    exact (hτs' q hq.2 _).2 rfl
  have h2 : (fun q => ι (τ q)) =ᶠ[𝓝 p] (P.transition i j ∘ B.proj) * fun q => ι (τ' q) := by
    filter_upwards [hpo] with q hq
    show _ = P.transition i j (B.proj q) * ι (τ' q)
    rw [h1 q hq, map_mul, map_groupTransition hq]
  have hπ : MDifferentiableAt I' I B.proj p := hB.contMDiff_proj.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt I 𝓘(ℝ, 𝔸) (P.transition i j) (B.proj p) :=
    ((P.contMDiffOn_transition i j).contMDiffAt
      (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hp)).mdifferentiableAt (by simp)
  have h3 := ((ht.comp p hπ).hasMFDerivAt.mul'
    (mdifferentiableAt_rep_coord (i := j) hι hτ' hp.2).hasMFDerivAt).mfderiv
  ext v
  have h4 : @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ q)) p v) =
      P.transition i j (B.proj p) * @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ' q)) p v) +
        @id 𝔸 (mfderiv I 𝓘(ℝ, 𝔸) (P.transition i j) (B.proj p) (mfderiv I' I B.proj p v)) *
          ι (τ' p) := by
    have h5 := mfderiv_comp_apply p ht hπ v
    rw [h2.mfderiv_eq, h3]
    exact congrArg (fun a : 𝔸 => P.transition i j (B.proj p) *
      @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ' q)) p v) + a * ι (τ' p)) h5
  have h6 : ι (τ p) = P.transition i j (B.proj p) * ι (τ' p) := h2.self_of_nhds
  have h7 : ι (τ p)⁻¹ = ι (τ' p)⁻¹ * P.transition j i (B.proj p) := by
    rw [h1 p hp, mul_inv_rev, map_mul]
    rw [← map_groupTransition (P := P) ⟨hp.2, hp.1⟩]
    refine congrArg (ι (τ' p)⁻¹ * ι ·) (inv_eq_of_mul_eq_one_left ?_)
    rw [groupTransition_mul hinj ⟨⟨hp.2, hp.1⟩, hp.2⟩, groupTransition_self hinj hp.2]
  have h8 : P.transition j i (B.proj p) * P.transition i j (B.proj p) = 1 := by
    rw [P.transition_mul j i j _ ⟨⟨hp.2, hp.1⟩, hp.2⟩, P.transition_self j _ hp.2]
  have h9 : A.form j (B.proj p) ![mfderiv I' I B.proj p v] = P.transition j i (B.proj p) *
      A.form i (B.proj p) ![mfderiv I' I B.proj p v] * P.transition i j (B.proj p) +
        P.transition j i (B.proj p) * @id 𝔸 (mfderiv I 𝓘(ℝ, 𝔸) (P.transition i j) (B.proj p)
          (mfderiv I' I B.proj p v)) := A.compatible i j _ hp _
  refine (A.spread_apply τ i p v).trans (Eq.trans ?_ (A.spread_apply τ' j p v).symm)
  rw [h4, h6, h7, h9]
  generalize @id 𝔸 (mfderiv I 𝓘(ℝ, 𝔸) (P.transition i j) (B.proj p) (mfderiv I' I B.proj p v)) = d
  generalize @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ' q)) p v) = c
  simp only [mul_add, add_mul, mul_assoc]
  rw [← mul_assoc (P.transition j i (B.proj p)) (P.transition i j (B.proj p)) c, h8, one_mul]
  abel

/-- A connection on the principal bundle is determined by the local forms. -/
theorem Connection.Reads.repDeriv_eq (hι : Continuous ι) (hs : P.Presents I' ι B s)
    (hΘ : B.IsConnection 𝓘(ℝ, F) I' hB Θ) (hA : A.Reads I' s Θ)
    (hτ : ContMDiffOn I' 𝓘(ℝ, F) ∞ τ (B.proj ⁻¹' P.baseSet i))
    (hτs : ∀ p, B.proj p ∈ P.baseSet i → ∀ g, op g • s i (B.proj p) = p ↔ g = τ p)
    (hp : B.proj p ∈ P.baseSet i) (v : TangentSpace I' p) :
    repDeriv (E := F) ι (Θ p v) = A.spread I' τ i p v := by
  have hpo := ((P.isOpen_baseSet i).preimage B.continuous_proj).mem_nhds hp
  have hπ : MDifferentiableAt I' I B.proj p := hB.contMDiff_proj.mdifferentiableAt (by simp)
  have hsi : MDifferentiableAt I I' (s i) (B.proj p) :=
    ((hs.contMDiffOn i).contMDiffAt ((P.isOpen_baseSet i).mem_nhds hp)).mdifferentiableAt (by simp)
  have h1 := repDeriv_apply_smul hι hΘ (hsi.comp p hπ)
    ((hτ.contMDiffAt hpo).mdifferentiableAt (by simp)) v
  have h2 : (fun q => op (τ q) • (s i ∘ B.proj) q) =ᶠ[𝓝 p] id := by
    filter_upwards [hpo] with q hq
    exact (hτs q hq _).2 rfl
  have h3 : mfderiv I' I' (fun q => op (τ q) • (s i ∘ B.proj) q) p v = (v : E') := by
    rw [h2.mfderiv_eq, mfderiv_id]
    rfl
  have h4 := mfderiv_comp_apply p hsi hπ v
  refine Eq.trans ?_ (h1.trans ((Eq.trans ?_ (A.spread_apply τ i p v).symm)))
  · refine congrArg (repDeriv (E := F) ι) ?_
    exact (PrincipalBundle.form_apply_congr Θ h2.self_of_nhds.symm v).trans
      (congrArg (fun w : E' => Θ (op (τ p) • (s i ∘ B.proj) p) w) h3.symm)
  · rw [mul_add, ← mul_assoc, hA i _ hp]
    exact congrArg (fun w : E' => ι (τ p)⁻¹ * repDeriv (E := F) ι (Θ (s i (B.proj p)) w) * ι (τ p) +
      ι (τ p)⁻¹ * @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ q)) p v)) h4

/-- **A connection by local forms is a connection on the principal bundle**, exactly one. -/
theorem Connection.existsUnique_isConnection [FiniteDimensional ℝ E]
    (hB : B.IsSmooth I 𝓘(ℝ, F) I') (hι : Continuous ι) (hinj : Injective ι)
    (hs : P.Presents I' ι B s) (A : P.Connection) :
    ∃! Θ : ∀ p : B.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K,
      B.IsConnection 𝓘(ℝ, F) I' hB Θ ∧ A.Reads I' s Θ := by
  choose τ hτ hτs using fun i => PrincipalBundle.exists_contMDiffOn_coord hB (P.isOpen_baseSet i)
    (hs.contMDiffOn i) (hs.proj_eq i)
  have hri : Injective (repDeriv (E := F) ι) := repDeriv_injective hι hinj
  obtain ⟨L, hL⟩ : ∃ L : 𝔸 →L[ℝ] F, ∀ ξ : F, L (repDeriv (E := F) ι ξ) = ξ := by
    obtain ⟨L, hL⟩ := (repDeriv (E := F) ι).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hri)
    exact ⟨LinearMap.toContinuousLinearMap L, fun ξ => LinearMap.congr_fun hL ξ⟩
  choose c hc using P.exists_mem
  let T (p : B.E) : E' →L[ℝ] F := L ∘L A.spread I' (τ (c (B.proj p))) (c (B.proj p)) p
  let Θ (p : B.E) : TangentSpace I' p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, F) K := T p
  have hr (i : P.ι) (p : B.E) (hp : B.proj p ∈ P.baseSet i) (v : TangentSpace I' p) :
      ∃ ξ : F, repDeriv (E := F) ι ξ = A.spread I' (τ i) i p v := by
    have h1 := A.mem_lieAlgebra i _ hp ![mfderiv I' I B.proj p v]
    rw [← range_repDeriv (E := F) hι hinj] at h1
    obtain ⟨ξ, hξ⟩ := h1
    have h2 : @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ i q)) p v) = ι (τ i p) *
        repDeriv (E := F) ι (mfderiv I' 𝓘(ℝ, F) (fun y => (τ i p)⁻¹ * τ i y) p v) :=
      mfderiv_rep_comp (E := F) hι (((hτ i).contMDiffAt (((P.isOpen_baseSet i).preimage
        B.continuous_proj).mem_nhds hp)).mdifferentiableAt (by simp)) v
    refine ⟨@id F (adjoint 𝓘(ℝ, F) K (τ i p)⁻¹ ξ) +
      @id F (mfderiv I' 𝓘(ℝ, F) (fun y => (τ i p)⁻¹ * τ i y) p v), ?_⟩
    rw [map_add]
    refine Eq.trans (congrArg₂ (· + ·) (repDeriv_adjoint hι _ _) rfl)
      (Eq.trans ?_ (A.spread_apply (τ i) i p v).symm)
    rw [h2, hξ, inv_inv, mul_add, ← mul_assoc (ι (τ i p)⁻¹) (ι (τ i p)), ← map_mul ι,
      inv_mul_cancel, map_one, one_mul, mul_assoc]
    rfl
  have hΘ (i : P.ι) (p : B.E) (hp : B.proj p ∈ P.baseSet i) (v : TangentSpace I' p) :
      repDeriv (E := F) ι (Θ p v) = A.spread I' (τ i) i p v := by
    obtain ⟨ξ, hξ⟩ := hr i p hp v
    have h1 : A.spread I' (τ (c (B.proj p))) (c (B.proj p)) p = A.spread I' (τ i) i p :=
      Connection.spread_eq hB hι hinj hs (hτs _) (hτ i) (hτs i) ⟨hc _, hp⟩
    have h2 : Θ p v = ξ := by
      refine Eq.trans ?_ (hL ξ)
      rw [hξ, ← h1]
      rfl
    rw [h2]
    exact hξ
  refine ⟨Θ, ⟨⟨?_, fun g p v => hri ?_, fun p ξ => hri ?_⟩, fun i x hx v => ?_⟩,
    fun Θ' h => funext fun p => ContinuousLinearMap.ext fun v => hri ?_⟩
  · intro v₀
    set i := c (B.proj v₀.1) with hi
    have ho : IsOpen (TotalSpace.proj ⁻¹' (B.proj ⁻¹' P.baseSet i) : Set (TangentBundle I' B.E)) :=
      ((P.isOpen_baseSet i).preimage B.continuous_proj).preimage (FiberBundle.continuous_proj _ _)
    have hm {f g : TangentBundle I' B.E → 𝔸} {W : Set (TangentBundle I' B.E)}
        (hf : ContMDiffOn I'.tangent 𝓘(ℝ, 𝔸) ∞ f W) (hg : ContMDiffOn I'.tangent 𝓘(ℝ, 𝔸) ∞ g W) :
        ContMDiffOn I'.tangent 𝓘(ℝ, 𝔸) ∞ (fun v => f v * g v) W :=
      (contDiff_fst.mul contDiff_snd).contMDiff.comp_contMDiffOn (hf.prodMk_space hg)
    have h1 : ContMDiffOn I'.tangent 𝓘(ℝ, F) ∞ (fun v : TangentBundle I' B.E => τ i v.1)
        (TotalSpace.proj ⁻¹' (B.proj ⁻¹' P.baseSet i)) :=
      (hτ i).comp (contMDiff_proj _).contMDiffOn fun v hv => hv
    have h2 := (Manifold.contMDiffOn_tangentBundle_iff (P.isOpen_baseSet i) (A.form i)).2
      (A.smoothOn i)
    have h3 : ContMDiffOn I'.tangent 𝓘(ℝ, 𝔸) ∞ (fun v : TangentBundle I' B.E =>
        A.form i (B.proj v.1) ![mfderiv I' I B.proj v.1 v.2])
        (TotalSpace.proj ⁻¹' (B.proj ⁻¹' P.baseSet i)) :=
      h2.comp (hB.contMDiff_proj.contMDiff_tangentMap le_rfl).contMDiffOn fun v hv => hv
    have h4 : ContMDiffOn I'.tangent 𝓘(ℝ, 𝔸) ∞ (fun v : TangentBundle I' B.E =>
        @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ i q)) v.1 v.2))
        (TotalSpace.proj ⁻¹' (B.proj ⁻¹' P.baseSet i)) := by
      have ho' := (P.isOpen_baseSet i).preimage B.continuous_proj
      have h := ((contMDiff_rep (E := F) hι).comp_contMDiffOn (hτ i)).contMDiffOn_tangentMapWithin
        (m := ∞) le_rfl ho'.uniqueMDiffOn
      refine ((contMDiff_snd_tangentBundle_modelSpace 𝔸 𝓘(ℝ, 𝔸)).comp_contMDiffOn h).congr
        fun v hv => ?_
      exact congrArg (fun D : E' →L[ℝ] 𝔸 => D v.2) (mfderivWithin_of_isOpen ho' hv).symm
    have h5 : ContMDiffOn I'.tangent 𝓘(ℝ, 𝔸) ∞
        (fun v : TangentBundle I' B.E => A.spread I' (τ i) i v.1 v.2)
        (TotalSpace.proj ⁻¹' (B.proj ⁻¹' P.baseSet i)) := by
      refine (hm ((contMDiff_rep (E := F) hι).comp_contMDiffOn h1.inv)
        ((hm h3 ((contMDiff_rep (E := F) hι).comp_contMDiffOn h1)).add h4)).congr fun v _ => ?_
      exact A.spread_apply (τ i) i v.1 v.2
    refine ((L.contMDiff.comp_contMDiffOn h5).contMDiffAt
      (ho.mem_nhds (hc (B.proj v₀.1)))).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds (hc (B.proj v₀.1))] with v hv
    exact (hL _).symm.trans (congrArg L (hΘ i v.1 hv v.2))
  · have hi := hc (B.proj p)
    set i := c (B.proj p)
    have hg : B.proj (op g • p) = B.proj p := B.proj_smul _ _
    have hi' : B.proj (op g • p) ∈ P.baseSet i := by rwa [hg]
    have hR : MDifferentiableAt I' I' (fun q : B.E => op g • q) p :=
      (hB.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have ht (q : B.E) (hq : B.proj q ∈ P.baseSet i) : τ i (op g • q) = τ i q * g := by
      refine ((hτs i _ (by rwa [B.proj_smul]) _).1 ?_).symm
      rw [B.proj_smul, op_mul, mul_smul, (hτs i q hq _).2 rfl]
    have h1 := mfderiv_comp_apply_of_eq (g := B.proj) (f := fun q : B.E => op g • q) p
      (hB.contMDiff_proj.mdifferentiableAt (by simp)) hR rfl v
    rw [show B.proj ∘ (fun q : B.E => op g • q) = B.proj from funext fun q => B.proj_smul _ _] at h1
    have h2 := mfderiv_comp_apply_of_eq (g := fun q => ι (τ i q)) (f := fun q : B.E => op g • q) p
      (mdifferentiableAt_rep_coord hι (hτ i) hi') hR rfl v
    have h3 := mfderiv_comp_apply_of_eq (g := (ContinuousLinearMap.mul ℝ 𝔸).flip (ι g))
      (f := fun q => ι (τ i q)) p (ContinuousLinearMap.mdifferentiableAt _)
      (mdifferentiableAt_rep_coord hι (hτ i) hi) rfl v
    rw [ContinuousLinearMap.mfderiv_eq] at h3
    have h4 : (fun q => ι (τ i q)) ∘ (fun q : B.E => op g • q) =ᶠ[𝓝 p]
        (ContinuousLinearMap.mul ℝ 𝔸).flip (ι g) ∘ fun q => ι (τ i q) := by
      filter_upwards [((P.isOpen_baseSet i).preimage B.continuous_proj).mem_nhds hi] with q hq
      show ι (τ i (op g • q)) = ι (τ i q) * ι g
      rw [ht q hq, map_mul]
    rw [h4.mfderiv_eq] at h2
    have h5 : @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ i q)) (op g • p)
        (mfderiv I' I' (fun q : B.E => op g • q) p v)) =
          @id 𝔸 (mfderiv I' 𝓘(ℝ, 𝔸) (fun q => ι (τ i q)) p v) * ι g := h2.symm.trans h3
    have hf {x y : M} (h : x = y) (w w' : E) (hw : w = w') :
        A.form i x ![w] = A.form i y ![w'] := by
      subst h hw
      rfl
    refine (hΘ i _ hi' _).trans ((A.spread_apply (τ i) i _ _).trans (Eq.trans ?_
      (repDeriv_adjoint hι _ _).symm))
    rw [hΘ i p hi v, A.spread_apply, h5, hf hg _ _ h1.symm, ht p hi, inv_inv, mul_inv_rev, map_mul,
      map_mul]
    simp only [mul_add, add_mul, mul_assoc]
  · have hi := hc (B.proj p)
    set i := c (B.proj p)
    have hO : MDifferentiableAt 𝓘(ℝ, F) I' (fun a : K => op a • p) 1 :=
      (hB.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp_apply_of_eq (g := B.proj) (f := fun a : K => op a • p) 1
      (hB.contMDiff_proj.mdifferentiableAt (by simp)) hO
      (show op (1 : K) • p = p by rw [op_one, one_smul]) ξ
    rw [show B.proj ∘ (fun a : K => op a • p) = fun _ => B.proj p from
      funext fun q => B.proj_smul _ _, mfderiv_const] at h1
    have h2 := mfderiv_comp_apply_of_eq (g := fun q => ι (τ i q)) (f := fun a : K => op a • p) 1
      (mdifferentiableAt_rep_coord hι (hτ i) hi) hO (by simp) ξ
    have h3 := mfderiv_comp_apply_of_eq (g := ContinuousLinearMap.mul ℝ 𝔸 (ι (τ i p)))
      (f := ι) 1 (ContinuousLinearMap.mdifferentiableAt _)
      ((contMDiff_rep (E := F) hι).mdifferentiableAt (by simp)) rfl ξ
    rw [ContinuousLinearMap.mfderiv_eq, (hasMFDerivAt_repDeriv_one (E := F) hι).mfderiv] at h3
    have h4 : (fun q => ι (τ i q)) ∘ (fun a : K => op a • p) =
        ContinuousLinearMap.mul ℝ 𝔸 (ι (τ i p)) ∘ ι := by
      funext a
      show ι (τ i (op a • p)) = ι (τ i p) * ι a
      rw [← map_mul, ← (hτs i _ (by rwa [B.proj_smul]) (τ i p * a)).1]
      rw [B.proj_smul, op_mul, mul_smul, (hτs i p hi _).2 rfl]
    rw [h4] at h2
    refine (hΘ i _ hi _).trans ((A.spread_apply (τ i) i _ _).trans ?_)
    have h5 : A.form i (B.proj p) ![mfderiv I' I B.proj p
        (mfderiv 𝓘(ℝ, F) I' (fun a : K => op a • p) 1 ξ)] = 0 :=
      (A.form i (B.proj p)).map_coord_zero 0 h1.symm
    rw [h5, zero_mul, zero_add]
    refine (congrArg (ι (τ i p)⁻¹ * ·) (h2.symm.trans h3)).trans ?_
    show ι (τ i p)⁻¹ * (ι (τ i p) * repDeriv (E := F) ι ξ) = _
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · have hp : B.proj (s i x) ∈ P.baseSet i := by rwa [hs.proj_eq i x hx]
    have hsi : MDifferentiableAt I I' (s i) x :=
      ((hs.contMDiffOn i).contMDiffAt ((P.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt
        (by simp)
    have ho := (P.isOpen_baseSet i).mem_nhds hx
    have h1 := mfderiv_comp_apply (g := B.proj) x (hB.contMDiff_proj.mdifferentiableAt (by simp))
      hsi v
    have h2 : B.proj ∘ s i =ᶠ[𝓝 x] id := by
      filter_upwards [ho] with y hy
      exact hs.proj_eq i y hy
    have h3 := mfderiv_comp_apply (g := fun q => ι (τ i q)) x
      (mdifferentiableAt_rep_coord hι (hτ i) hp) hsi v
    have h5 (y : M) (hy : y ∈ P.baseSet i) : τ i (s i y) = 1 := by
      refine ((hτs i _ (by rwa [hs.proj_eq i y hy]) _).1 ?_).symm
      rw [hs.proj_eq i y hy, op_one, one_smul]
    have h4 : (fun q => ι (τ i q)) ∘ s i =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [ho] with y hy
      show ι (τ i (s i y)) = 1
      rw [h5 y hy, map_one]
    rw [h2.mfderiv_eq, mfderiv_id] at h1
    rw [h4.mfderiv_eq, mfderiv_const] at h3
    have hf {x y : M} (h : x = y) (w w' : E) (hw : w = w') :
        A.form i x ![w] = A.form i y ![w'] := by
      subst h hw
      rfl
    refine Eq.symm ((hΘ i _ hp _).trans ((A.spread_apply (τ i) i _ _).trans ?_))
    rw [h5 x hx, inv_one, map_one, one_mul, mul_one, hf (hs.proj_eq i x hx) _ _ h1.symm]
    exact (congrArg (A.form i x ![v] + ·) h3.symm).trans (add_zero _)
  · exact (h.2.repDeriv_eq hι hs h.1 (hτ _) (hτs _) (hc (B.proj p)) v).trans (hΘ _ p (hc _) v).symm

end Gauge.MatrixBundle
