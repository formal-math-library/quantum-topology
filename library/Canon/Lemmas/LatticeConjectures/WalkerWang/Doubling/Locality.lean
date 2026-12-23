import Canon.Lemmas.LatticeConjectures.WalkerWang.Doubling.Operators
import Canon.Lemmas.LatticeConjectures.Skein.GroundProjectors
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion

/-!
# The plaquette operators on the whole space

On configurations that are admissible everywhere the plaquette operators are commuting
projections. A product of the operators of two plaquettes `p`, `q` only sees the vertices of the
two curves, so these facts hold on every configuration: cut the edges along which neither curve
runs and double, and the configurations to compare become admissible everywhere.

## Main results

* `LatticeConjectures.PlaquetteCurves.commute_plaquetteOp`: any two plaquette operators commute.
* `LatticeConjectures.PlaquetteCurves.isStarProjection_plaquetteOp`: each is an orthogonal
  projection.
-/

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures.Modular

open scoped InnerProductSpace

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {P : Type*}
  (L : PlaquetteCurves Γ P) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

namespace Doubling

omit [Fintype M] [DecidableEq M] in
/-- The edges along which neither of two curves runs. -/
noncomputable def cutEdges (p q : P) (e : E) : Bool :=
  decide (∀ x ∈ L.loop p ++ L.loop q, x.2.1 = false → Γ.edge x.1 ≠ e)

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The two curves run along no cut edge. -/
theorem isClean_cutEdges (p q : P) :
    IsClean L (cutEdges L p q) p ∧ IsClean L (cutEdges L p q) q := by
  constructor <;> intro x hx hm <;> refine decide_eq_false fun h => h x ?_ hm rfl
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ hx

omit [Fintype V] [Fintype E] in
/-- Both ends of an edge that is not cut lie on the curves. -/
theorem vert_mem_of_cutEdges_eq_false (p q : P) (d : D)
    (h : cutEdges L p q (Γ.edge d) = false) :
    Γ.vert d ∈ L.plaquetteVertices p ∪ L.plaquetteVertices q := by
  have h := of_decide_eq_false h
  push Not at h
  obtain ⟨x, hx, hm, hed⟩ := h
  have key : ∀ r, x ∈ L.loop r → Γ.vert d ∈ L.plaquetteVertices r := by
    intro r hr
    rw [PlaquetteCurves.plaquetteVertices, List.mem_toFinset]
    rcases (Γ.edge_eq_iff x.1 d).1 hed with rfl | rfl
    · exact List.mem_map.2 ⟨x, hr, rfl⟩
    · refine List.mem_map.2 ⟨L.chord (joinPoint x), L.entersAt_iff_mem_loop.1 ?_, ?_⟩
      · refine (L.isCurveFamily.entersAt_next_iff r _).1 ?_
        rw [L.chord_chord, joinPoint_joinPoint]
        exact L.entersAt_iff_mem_loop.2 hr
      · rw [L.chord_vert, (joinPoint_mid hm).1]
  rcases List.mem_append.1 hx with hx | hx
  · exact Finset.mem_union_left _ (key p hx)
  · exact Finset.mem_union_right _ (key q hx)

/-- An entry of an operator is a coordinate of the image of a basis vector. -/
theorem apply_single_eq_entries
    (A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (A (EuclideanSpace.single c 1)).ofLp c' = entries A c' c := by
  conv_lhs => rw [← (Matrix.toEuclideanCLM (𝕜 := ℂ)).apply_symm_apply A]
  rw [EuclideanSpace.single, ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp,
      Matrix.mulVec_single_one]
  rfl

/-- An entry of a plaquette operator keeps admissibility at every vertex. -/
theorem isAdmissibleAt_iff_of_plaquetteOp_ne_zero {p : P}
    {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : entries (L.plaquetteOp T B b p) c' c ≠ 0)
    (v : V) : T.IsAdmissibleAt Γ b.1 c' v ↔ T.IsAdmissibleAt Γ b.1 c v := by
  have hc := congrArg (fun A => entries A c' c) (L.commute_vertexProj_plaquetteOp T B b v p).eq
  simp only [entries, map_mul, vertexProj, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal] at hc
  split_ifs at hc with h1 h2 h2
  · exact iff_of_true h1 h2
  · rw [one_mul, mul_zero] at hc
    exact absurd hc h
  · rw [mul_one, zero_mul] at hc
    exact absurd hc.symm h
  · exact iff_of_false h1 h2

variable {b} {τ : E → Bool} {U : Finset V} (hU : ∀ d, τ (Γ.edge d) = false → Γ.vert d ∈ U)

variable (b) in
open Classical in
/-- The matrix that takes the configurations that agree with `c₀` to their images. -/
noncomputable def liftMatrix (c₀ : (x : E ⊕ V) → T.SiteBasis Γ x) :
    Matrix ((x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (map Γ b τ) x)
      ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ :=
  Matrix.of fun z c => if Agree τ U c₀ c ∧ z = lift B hU c₀ c then 1 else 0

include hU

omit hU in
/-- What a plaquette operator of a clean curve takes from a configuration agrees with it away
from the curves. -/
theorem agree_of_plaquetteOp_ne_zero {p : P} (hp : IsClean L τ p)
    (hpU : L.plaquetteVertices p ⊆ U) {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (h : entries (L.plaquetteOp T B b p) c' c ≠ 0) : Agree τ U c c' := by
  obtain ⟨he, hv, -⟩ := conditions_of_plaquetteOp_ne_zero L B b h
  refine ⟨fun d hd => ?_, fun v hvU => hv v fun hm => hvU (hpU hm)⟩
  have hlab := he (Γ.edge d) fun x hx hm e => by
    have := hp x hx hm
    rw [e, hd] at this
    exact Bool.noConfusion this
  by_cases ho : b.1 (Γ.edge d) = d
  · rwa [ho] at hlab
  · rwa [b.2.dir_edge_eq_flip ho, dartLabel_flip, dartLabel_flip,
      (Function.Involutive.injective T.dual_dual).eq_iff] at hlab

omit hU [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Agreement is transitive. -/
theorem Agree.trans {c₀ c c' : (x : E ⊕ V) → T.SiteBasis Γ x} (h : Agree τ U c₀ c)
    (h' : Agree τ U c c') : Agree τ U c₀ c' :=
  ⟨fun d hd => (h'.1 d hd).trans (h.1 d hd), fun v hv => (h'.2 v hv).trans (h.2 v hv)⟩

omit hU [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Agreement is symmetric. -/
theorem Agree.symm {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x} (h : Agree τ U c₀ c) :
    Agree τ U c c₀ :=
  ⟨fun d hd => (h.1 d hd).symm, fun v hv => (h.2 v hv).symm⟩

omit hU [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An edge of the copies that a clean curve runs along is an uncut edge of the first copy. -/
theorem not_runs_curves {p : P} (hp : IsClean L τ p) {d : D} {i : Bool}
    (hdi : τ (Γ.edge d) = true ∨ i = true) :
    ∀ y ∈ (curves L b τ).loop (cleanPlaquette L b τ p), y.2.1 = false →
      (map Γ b τ).edge y.1 ≠ (map Γ b τ).edge (d, i) := by
  intro y hy hm
  rw [loop_curves L b τ hp] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  have hτx : τ (Γ.edge x.1) = false := hp x hx hm
  change edgeFun Γ b τ (x.1, false) ≠ edgeFun Γ b τ (d, i)
  intro e
  simp only [edgeFun, hτx, Bool.false_eq_true, if_false, Prod.mk.injEq] at e
  obtain ⟨h1, h2⟩ := e
  rw [h1] at hτx
  rcases hdi with h | h
  · rw [hτx] at h
    exact Bool.noConfusion h
  · rw [hτx, h] at h2
    exact Bool.noConfusion h2

/-- A non-zero entry of a clean plaquette of the copies at an image comes from an image. -/
theorem exists_lift_eq_of_plaquetteOp_ne_zero {p : P} (hp : IsClean L τ p)
    (hpU : L.plaquetteVertices p ⊆ U) {c₀ c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : Agree τ U c₀ c) {z : (x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (map Γ b τ) x}
    (h : entries ((curves L b τ).plaquetteOp T B (branch Γ b τ) (cleanPlaquette L b τ p)) z
      (lift B hU c₀ c) ≠ 0) :
    ∃ c', Agree τ U c₀ c' ∧ lift B hU c₀ c' = z := by
  obtain ⟨he, hv, -⟩ := conditions_of_plaquetteOp_ne_zero _ B _ h
  refine exists_lift_eq B hU hc (fun d i hdi => ?_) fun v i hvi => hv (v, i) fun hm => ?_
  · have hlab := he ((map Γ b τ).edge (d, i)) (not_runs_curves L hp hdi)
    rw [← dartLabel_lift B hU c₀ c (d, i)]
    by_cases ho : (branch Γ b τ).1 ((map Γ b τ).edge (d, i)) = (d, i)
    · rwa [ho] at hlab
    · rw [(branch Γ b τ).2.dir_edge_eq_flip ho, dartLabel_flip, dartLabel_flip] at hlab
      exact Function.Involutive.injective T.dual_dual hlab
  · obtain ⟨h1, h2⟩ := (mem_plaquetteVertices_curves L hp).1 hm
    rcases hvi with hvi | hvi
    · exact hvi (hpU h2)
    · exact Bool.noConfusion (hvi.symm.trans h1)

/-- **Intertwining.** The operator on the copies of a clean plaquette, after the map to images,
is the map to images after its operator. -/
theorem entries_mul_liftMatrix {p : P} (hp : IsClean L τ p) (hpU : L.plaquetteVertices p ⊆ U)
    (c₀ : (x : E ⊕ V) → T.SiteBasis Γ x) :
    entries ((curves L b τ).plaquetteOp T B (branch Γ b τ) (cleanPlaquette L b τ p)) *
        liftMatrix B b hU c₀ =
      liftMatrix B b hU c₀ * entries (L.plaquetteOp T B b p) := by
  classical
  ext z c
  simp only [Matrix.mul_apply, liftMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul]
  by_cases hc : Agree τ U c₀ c
  · rw [Fintype.sum_eq_single (lift B hU c₀ c) fun w hw => if_neg fun h => hw h.2,
      if_pos ⟨hc, rfl⟩]
    by_cases hz : ∃ c', Agree τ U c₀ c' ∧ lift B hU c₀ c' = z
    · obtain ⟨c', hc', rfl⟩ := hz
      rw [Fintype.sum_eq_single c' fun w hw =>
          if_neg fun h => hw (lift_injOn B hU h.1 hc' h.2.symm),
        if_pos ⟨hc', rfl⟩, plaquetteOp_lift L B hp hU hpU hc' hc]
    · rw [Fintype.sum_eq_zero _ fun w => if_neg fun h => hz ⟨w, h.1, h.2.symm⟩]
      by_contra h
      exact hz (exists_lift_eq_of_plaquetteOp_ne_zero L B hU hp hpU hc h)
  · rw [Fintype.sum_eq_zero _ fun w => if_neg fun h => hc h.1,
      Fintype.sum_eq_zero _ fun w => ?_]
    split_ifs with hw
    · by_contra h
      exact hc (hw.1.trans (Agree.symm (agree_of_plaquetteOp_ne_zero L B hp hpU h)))
    · rfl

omit hU

end Doubling

namespace PlaquetteCurves

open Doubling

/-- On configurations admissible everywhere two plaquette operators commute and each is
idempotent. -/
theorem entries_mul_plaquetteOp_of_forall_admissible [Finite P] (p q : P)
    {z₀ : (x : E ⊕ V) → T.SiteBasis Γ x} (h₀ : ∀ v, T.IsAdmissibleAt Γ b.1 z₀ v)
    (z : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (entries (L.plaquetteOp T B b p) * entries (L.plaquetteOp T B b q)) z z₀ =
      (entries (L.plaquetteOp T B b q) * entries (L.plaquetteOp T B b p)) z z₀ ∧
    (entries (L.plaquetteOp T B b p) * entries (L.plaquetteOp T B b p)) z z₀ =
      entries (L.plaquetteOp T B b p) z z₀ := by
  classical
  let _ := Fintype.ofFinite P
  obtain ⟨-, -, -, hxy⟩ := commuting_projections_of_nets (L := L) (T := T) (b := b) (B := B)
    (fun r s => loopOp_mul_admissibleProjection_eq (L := L) (T := T) (B := B) (b := b)
      L.trivalent r s)
    (fun lab act₁ act₂ hd => netOperator_mul_netOperator L lab B L.trivalent b hd)
    (fun r s t => netOperator_mul_eq_sum (L := L) (b := b) (s := s) (t := t) B
      (p₀ := r) (act := fun a => decide (a = r)) fun _ => decide_eq_true_iff)
    fun r x => L.norm_plaquetteOp_apply_le B b r x
  have hfix : ∀ v, T.vertexProj Γ b v (EuclideanSpace.single z₀ 1) =
      EuclideanSpace.single z₀ 1 := fun v => by
    rw [vertexProj, EuclideanSpace.single, ← PiLp.toLp_single, Matrix.toEuclideanCLM_toLp,
      Matrix.mulVec_single_one]
    congr 1
    funext w
    by_cases hw : w = z₀
    · subst hw
      simp [h₀ v]
    · simp [hw]
  have hcomp : ∀ r s, entries (L.plaquetteOp T B b r) * entries (L.plaquetteOp T B b s) =
      entries (L.plaquetteOp T B b r * L.plaquetteOp T B b s) := fun r s => (map_mul _ _ _).symm
  obtain ⟨-, hidem, hcomm⟩ := hxy _ _ hfix hfix p
  constructor
  · rw [hcomp, hcomp, ← apply_single_eq_entries, ← apply_single_eq_entries, mul_apply_eq_comp,
      mul_apply_eq_comp, hcomm q]
  · rw [hcomp, ← apply_single_eq_entries, ← apply_single_eq_entries, mul_apply_eq_comp, hidem]

/-- The facts at a configuration that is admissible along the two curves. -/
theorem entries_mul_plaquetteOp_of_admissible (p q : P) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x)
    (h₀ : ∀ v ∈ L.plaquetteVertices p ∪ L.plaquetteVertices q, T.IsAdmissibleAt Γ b.1 c v) :
    (entries (L.plaquetteOp T B b p) * entries (L.plaquetteOp T B b q)) c' c =
      (entries (L.plaquetteOp T B b q) * entries (L.plaquetteOp T B b p)) c' c ∧
    (entries (L.plaquetteOp T B b p) * entries (L.plaquetteOp T B b p)) c' c =
      entries (L.plaquetteOp T B b p) c' c := by
  classical
  let τ := cutEdges L p q
  have hU := vert_mem_of_cutEdges_eq_false L p q
  obtain ⟨hp, hq⟩ := isClean_cutEdges L p q
  have hpU : L.plaquetteVertices p ⊆ L.plaquetteVertices p ∪ L.plaquetteVertices q :=
    Finset.subset_union_left
  have hqU : L.plaquetteVertices q ⊆ L.plaquetteVertices p ∪ L.plaquetteVertices q :=
    Finset.subset_union_right
  let z₀ := lift (b := b) B hU c c
  obtain ⟨e1, e2⟩ := forall_and.1 fun z => entries_mul_plaquetteOp_of_forall_admissible
    (curves L b τ) B (branch Γ b τ) (cleanPlaquette L b τ p) (cleanPlaquette L b τ q)
    (z₀ := z₀) (isAdmissibleAt_lift B hU L.trivalent h₀) z
  let J := liftMatrix (b := b) B hU c
  have hJp := entries_mul_liftMatrix (b := b) L B hU hp hpU c
  have hJq := entries_mul_liftMatrix (b := b) L B hU hq hqU c
  have hcol : ∀ (N : Matrix ((x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (map Γ b τ) x)
      ((x : (E × Bool) ⊕ (V × Bool)) → T.SiteBasis (map Γ b τ) x) ℂ) z,
      (N * J) z c = N z z₀ := fun N z => by
    simp only [Matrix.mul_apply, J, liftMatrix, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_eq_single z₀ fun w hw => if_neg fun h => hw h.2,
      if_pos ⟨agree_self c, rfl⟩]
  have hrow : ∀ (X : Matrix ((x : E ⊕ V) → T.SiteBasis Γ x) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ)
      {a : (x : E ⊕ V) → T.SiteBasis Γ x}, Agree τ _ c a →
      (J * X) (lift B hU c a) c = X a c := fun X a ha => by
    simp only [Matrix.mul_apply, J, liftMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_eq_single a fun w hw =>
      if_neg fun h => hw (lift_injOn B hU h.1 ha h.2.symm), if_pos ⟨ha, rfl⟩]
  by_cases hag : Agree τ (L.plaquetteVertices p ∪ L.plaquetteVertices q) c c'
  · constructor
    · refine (hrow _ hag).symm.trans (Eq.trans ?_ (hrow _ hag))
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hJp, ← hJq, Matrix.mul_assoc,
        Matrix.mul_assoc, ← hJp, ← hJq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcol, hcol]
      exact e1 _
    · refine (hrow _ hag).symm.trans (Eq.trans ?_ (hrow _ hag))
      rw [← Matrix.mul_assoc, ← hJp, Matrix.mul_assoc, ← hJp, ← Matrix.mul_assoc, hcol, hcol]
      exact e2 _
  · have hzero : ∀ r s, IsClean L τ r → IsClean L τ s →
        L.plaquetteVertices r ⊆ L.plaquetteVertices p ∪ L.plaquetteVertices q →
        L.plaquetteVertices s ⊆ L.plaquetteVertices p ∪ L.plaquetteVertices q →
        (entries (L.plaquetteOp T B b r) * entries (L.plaquetteOp T B b s)) c' c = 0 := by
      intro r s hr hs hrU hsU
      by_contra h
      rw [Matrix.mul_apply] at h
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact hag ((agree_of_plaquetteOp_ne_zero L B hs hsU (right_ne_zero_of_mul hm)).trans
        (agree_of_plaquetteOp_ne_zero L B hr hrU (left_ne_zero_of_mul hm)))
    refine ⟨(hzero p q hp hq hpU hqU).trans (hzero q p hq hp hqU hpU).symm,
      (hzero p p hp hp hpU hpU).trans (Eq.symm ?_)⟩
    by_contra h
    exact hag (agree_of_plaquetteOp_ne_zero L B hp hpU h)

/-- **The facts at a basis vector.** The products of two plaquette operators, and a plaquette
operator and its square, have equal entries on every configuration. -/
theorem entries_mul_plaquetteOp (p q : P) (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (entries (L.plaquetteOp T B b p) * entries (L.plaquetteOp T B b q)) c' c =
      (entries (L.plaquetteOp T B b q) * entries (L.plaquetteOp T B b p)) c' c ∧
    (entries (L.plaquetteOp T B b p) * entries (L.plaquetteOp T B b p)) c' c =
      entries (L.plaquetteOp T B b p) c' c := by
  classical
  let Bm : P → Matrix _ _ ℂ := fun r => entries (L.plaquetteOp T B b r)
  have hmid : ∀ r s, (Bm r * Bm s) c' c ≠ 0 →
      ∃ m, Bm r c' m ≠ 0 ∧ Bm s m c ≠ 0 := fun r s h => by
    rw [Matrix.mul_apply] at h
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨m, left_ne_zero_of_mul hm, right_ne_zero_of_mul hm⟩
  have hadm : ∀ r s, (Bm r * Bm s) c' c ≠ 0 →
      ∀ v ∈ L.plaquetteVertices r ∪ L.plaquetteVertices s, T.IsAdmissibleAt Γ b.1 c v := by
    intro r s h v hv
    obtain ⟨m, hr, hs⟩ := hmid r s h
    rcases Finset.mem_union.1 hv with hv | hv
    · exact (isAdmissibleAt_iff_of_plaquetteOp_ne_zero L B b hs v).1
        ((conditions_of_plaquetteOp_ne_zero L B b hr).2.2 v hv)
    · exact (conditions_of_plaquetteOp_ne_zero L B b hs).2.2 v hv
  let U := L.plaquetteVertices p ∪ L.plaquetteVertices q
  by_cases h₀ : ∀ v ∈ U, T.IsAdmissibleAt Γ b.1 c v
  swap
  · constructor
    · have h1 : (Bm p * Bm q) c' c = 0 := by_contra fun h => h₀ (hadm p q h)
      have h2 : (Bm q * Bm p) c' c = 0 := by_contra fun h => h₀ fun v hv =>
        hadm q p h v (by rwa [Finset.union_comm])
      exact h1.trans h2.symm
    · by_cases h₁ : ∀ v ∈ L.plaquetteVertices p, T.IsAdmissibleAt Γ b.1 c v
      · exact (L.entries_mul_plaquetteOp_of_admissible B b p p c' c
          (by simpa using h₁)).2
      · have h1 : (Bm p * Bm p) c' c = 0 := by_contra fun h => h₁ fun v hv =>
          hadm p p h v (Finset.mem_union_left _ hv)
        have h2 : Bm p c' c = 0 := by_contra fun h =>
          h₁ (conditions_of_plaquetteOp_ne_zero L B b h).2.2
        exact h1.trans h2.symm
  · exact L.entries_mul_plaquetteOp_of_admissible B b p q c' c h₀

/-- **Any two plaquette operators commute, on the whole space.** -/
theorem commute_plaquetteOp (p q : P) :
    Commute (L.plaquetteOp T B b p) (L.plaquetteOp T B b q) := by
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  simp only [map_mul]
  exact Matrix.ext fun c' c => (L.entries_mul_plaquetteOp B b p q c' c).1

/-- **Every plaquette operator is an orthogonal projection of the whole space.** -/
theorem isStarProjection_plaquetteOp (p : P) : IsStarProjection (L.plaquetteOp T B b p) := by
  have hidem : L.plaquetteOp T B b p * L.plaquetteOp T B b p = L.plaquetteOp T B b p := by
    refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
    simp only [map_mul]
    exact Matrix.ext fun c' c => (L.entries_mul_plaquetteOp B b p p c' c).2
  refine ⟨hidem, ?_⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  exact fun x y => inner_apply_left_eq_of_idempotent_contraction _ ⊤ (fun _ _ => trivial)
    (fun z _ => by rw [← mul_apply_eq_comp, hidem])
    (fun z _ => L.norm_plaquetteOp_apply_le B b p z) trivial trivial

end PlaquetteCurves

end LatticeConjectures
