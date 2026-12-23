/-
The parts of a resolution over the edges of the cube.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandlePoints
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Moved
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Steps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.StrandCharts

/-!
# Edges of a resolution

The ends of a resolution belong to the vertices of a cube.  Over an edge of the cube all planes but
one are far out on an axis.  There a bundle of spheres over a resolution is the bundle over its
edge, and a handle is a bundle or a handle over a vertex.

## Main definitions

* `SymplecticKhovanov.edgeSet ρ V S k`: the part of `V` over an edge.

## Main results

* `SymplecticKhovanov.IsResolution.mono`: the distance on the axes can be taken larger.
* `SymplecticKhovanov.IsTrace.edgeSet_eq`: the part over an edge does not depend on the distance.
* `SymplecticKhovanov.IsTrace.edgeSet_handleSet_last`,
  `SymplecticKhovanov.IsHandle.exists_edgeSet_handleSet`: the edges of a handle.
-/

open Set Function Metric SeidelSmith EmbeddedKahler

noncomputable section

namespace SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d N : ℕ}

/-- The part of `V` over the edge of the cube at `S` in the direction `k`, at the distance `ρ`. -/
def edgeSet (ρ : ℝ) (V : Set (PlaneSpace E N)) (S : Fin N → Bool) (k : Fin N) :
    Set (PlaneSpace E 1) :=
  {p | planePoint p.fst (update (corner ρ S) k (p.snd 0)) ∈ V}

section Radius

variable {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y K : Set E} {a : E → ℝ} {L : (Fin N → Bool) → Set E}
  {b : (Fin N → Bool) → E → ℝ} {V : Set (PlaneSpace E N)} {θ : PlaneSpace E N → ℝ} {r r' : ℝ}

theorem norm_corner {t : ℝ} (ht : 0 ≤ t) (S : Fin N → Bool) (k : Fin N) : ‖corner t S k‖ = t := by
  simp only [corner]
  split_ifs <;> simp [abs_of_nonneg ht]

theorem corner_mul (c t : ℝ) (S : Fin N → Bool) (k : Fin N) :
    corner (c * t) S k = c * corner t S k := by
  simp only [corner]
  split_ifs <;> push_cast <;> ring

/-- The part over an edge does not depend on the distance. -/
theorem IsTrace.edgeSet_eq (h : IsTrace d K L V r) (hr : r ≤ r') (S : Fin N → Bool) (k : Fin N) :
    edgeSet r' V S k = edgeSet r V S k := by
  ext p
  let O (l : Fin N) : Set ℂ := if l = k then {p.snd 0} else (fun t => corner t S l) '' Ici r
  have hO : ∀ t, r ≤ t → ∀ l, update (corner t S) k (p.snd 0) l ∈ O l ∩ univ := fun t ht l => by
    refine ⟨?_, trivial⟩
    by_cases hl : l = k
    · subst hl
      simp [O]
    · simp only [O, hl, if_false, update_of_ne, ne_eq, not_false_eq_true]
      exact ⟨t, ht, rfl⟩
  have key := iff_of_forall_update (Q := fun ζ => planePoint p.fst ζ ∈ V) (O := O)
    (P := fun _ => univ) (fun ζ hζ l hl => ⟨trivial, ?_⟩) (hO r le_rfl) fun l => (hO r' hr l).1
  · exact key.trans (and_iff_left fun _ => trivial)
  · rintro z ⟨hz, -⟩
    by_cases hlk : l = k
    · simp only [O, hlk, if_true, mem_singleton_iff] at hl hz
      rw [hz, ← hl, hlk, update_eq_self]
      exact hζ
    · simp only [O, hlk, if_false] at hl hz
      obtain ⟨t, ht, h1⟩ := hl
      obtain ⟨t', ht', rfl⟩ := hz
      dsimp only at h1 ⊢
      have h2 : 0 < t := h.pos.trans_le ht
      have h3 : 0 < t' := h.pos.trans_le ht'
      have h4 : corner t' S l = (t' / t : ℝ) * ζ l := by
        rw [← h1, ← corner_mul, div_mul_cancel₀ _ h2.ne']
      rw [h4]
      refine h.update_mem _ hζ l ?_ _ ?_
      · change r ≤ ‖ζ l‖
        rwa [← h1, norm_corner h2.le]
      · change r ≤ ‖_ * ζ l‖
        rwa [← h4, norm_corner h3.le]

/-- The distance on the axes can be taken larger. -/
theorem IsTrace.mono (h : IsTrace d K L V r) (hr : r ≤ r') : IsTrace d K L V r' where
  __ := h
  pos := h.pos.trans_le hr
  mem_axes p hp k hk := h.mem_axes p hp k (hr.trans hk)
  update_mem p hp k hk c hc := h.update_mem p hp k (hr.trans hk) c (hr.trans hc)
  mem_corner_iff S y := by
    have h1 : 0 < r' := h.pos.trans_le hr
    rw [h.mem_iff_mem_axes fun k => ⟨hr.trans_eq (norm_corner h1.le S k).symm, ?_⟩]
    · exact and_iff_left (corner_mem_axes r' S)
    · rwa [corner_coordinate]

/-- The distance on the axes can be taken larger. -/
theorem IsResolution.mono (h : IsResolution Y η K a L b V θ r) (hr : r ≤ r') :
    IsResolution Y η K a L b V θ r' where
  __ := h.toIsTrace.mono hr
  grading_zero := h.grading_zero
  grading_corner S y hy := by rw [h.grading_corner S y hy, h.grading_corner_eq hy hr]
  isGradedLagrangian := h.isGradedLagrangian

end Radius

/-! ### Edges of images and bundles -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The edges of an image. -/
theorem edgeSet_planesImage (φ : E → F) {s : ℝ} (hs : s ≠ 0) (ρ : ℝ) (V : Set (PlaneSpace E N))
    (S : Fin N → Bool) (k : Fin N) :
    edgeSet (s * ρ) (planesImage φ s V) S k = planesImage φ s (edgeSet ρ V S k) := by
  ext w
  constructor
  · rintro ⟨q, hq, h⟩
    have h1 : φ q.fst = w.fst := congrArg WithLp.fst h
    have h2 : ∀ l, (s : ℂ) * q.snd l = update (corner (s * ρ) S) k (w.snd 0) l := fun l =>
      congrFun (congrArg (fun x : PlaneSpace F N => x.snd.ofLp) h) l
    refine ⟨planePoint q.fst fun _ => q.snd k, ?_, ?_⟩
    · have h3 : planePoint q.fst (update (corner ρ S) k (q.snd k)) = q := by
        refine WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun l => ?_)))
        change update (corner ρ S) k (q.snd k) l = q.snd l
        by_cases hl : l = k
        · rw [hl, update_self]
        · have h4 := h2 l
          rw [update_of_ne hl, corner_mul] at h4
          rw [update_of_ne hl, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs) h4]
      exact (congrArg (· ∈ V) h3).mpr hq
    · refine WithLp.ofLp_injective 2 (Prod.ext h1 (WithLp.ofLp_injective 2 (funext fun l => ?_)))
      have h4 := h2 k
      rw [update_self] at h4
      rw [Subsingleton.elim l 0]
      exact h4
  · rintro ⟨q, hq, rfl⟩
    refine ⟨_, hq, WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2
      (funext fun l => ?_)))⟩
    change (s : ℂ) * update (corner ρ S) k (q.snd 0) l =
      update (corner (s * ρ) S) k ((s : ℂ) * q.snd 0) l
    by_cases hl : l = k
    · rw [hl, update_self, update_self]
    · rw [update_of_ne hl, update_of_ne hl, corner_mul]

/-- The edges of a bundle of spheres. -/
theorem edgeSet_arcPlanes {n : ℕ} (c : Fin (2 * n) → ℂ) (j : Fin (2 * n)) (p q : ℂ) (Γ : Set ℂ)
    (ρ : ℝ) (V : Set (PlaneSpace (Slice n) N)) (S : Fin N → Bool) (k : Fin N) :
    edgeSet ρ (arcPlanes c j p q Γ V) S k = arcPlanes c j p q Γ (edgeSet ρ V S k) := by
  ext w
  constructor
  · rintro ⟨z, hz, m, hm, h⟩
    have h1 : w.fst = strandChart c j (z.fst, m) :=
      congrArg (fun x : PlaneSpace (Slice (n + 1)) N => x.fst) h
    have h2 : update (corner ρ S) k (w.snd 0) = z.snd.ofLp :=
      congrArg (fun x : PlaneSpace (Slice (n + 1)) N => x.snd.ofLp) h
    refine ⟨planePoint z.fst w.snd, ?_, m, hm, ?_⟩
    · change planePoint z.fst (update (corner ρ S) k (w.snd 0)) ∈ V
      rw [h2]
      exact hz
    · exact WithLp.ofLp_injective 2 (Prod.ext h1 rfl)
  · rintro ⟨z, hz, m, hm, rfl⟩
    exact ⟨_, hz, m, hm, rfl⟩

/-! ### Edges of handles -/

variable {η : ℝ} {H : Handle} {L : (Fin N → Bool) → Set E} {K : Set E} {V : Set (PlaneSpace E N)}
  {r ρ : ℝ} {P : E → Matrix (Fin 2) (Fin 2) ℂ} {Ψ : E × Matrix (Fin 2) (Fin 2) ℂ → F}

/-- A point over an edge in the last direction. -/
theorem update_corner_last (ρ : ℝ) (S : Fin (N + 1) → Bool) (z : ℂ) :
    update (corner ρ S) (Fin.last N) z =
      Fin.snoc (α := fun _ => ℂ) (corner ρ fun l => S l.castSucc) z := by
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [update_self, Fin.snoc_last]
  · rw [update_of_ne (Fin.castSucc_lt_last l).ne, Fin.snoc_castSucc]
    rfl

/-- A point over an edge in another direction. -/
theorem update_corner_castSucc (ρ : ℝ) (S : Fin (N + 1) → Bool) (k : Fin N) (z : ℂ) :
    update (corner ρ S) k.castSucc z = Fin.snoc (α := fun _ => ℂ)
      (update (corner ρ fun l => S l.castSucc) k z) (corner ρ S (Fin.last N)) := by
  funext l
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [update_of_ne (Fin.castSucc_lt_last k).ne', Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    by_cases hl : l = k
    · rw [hl, update_self, update_self]
    · rw [update_of_ne hl, update_of_ne fun h => hl (Fin.castSucc_injective N h)]
      rfl

/-- **In the last direction** a handle has the handles over the ends. -/
theorem IsTrace.edgeSet_handleSet_last (h : IsTrace d K L V r) (hρ : r ≤ ρ) (ε : Bool)
    (S : Fin (N + 1) → Bool) : edgeSet ρ (handleSet ε η H P Ψ V) S (Fin.last N) =
      handleSet ε η H P Ψ (withLines 0 (L fun l => S l.castSucc)) := by
  have h1 := (h.mono hρ).mem_corner_iff fun l => S l.castSucc
  ext w
  constructor
  · rintro ⟨p, hp, v, hv, s, t, hs, hw⟩
    rw [update_corner_last] at hw
    have h2 : w.fst = Ψ (p.fst, handleMatrix ε η H (P p.fst) v t) :=
      congrArg (fun x : PlaneSpace F (N + 1) => x.fst) hw
    have h3 : Fin.snoc (α := fun _ => ℂ) (corner ρ fun l => S l.castSucc) (w.snd 0) =
        Fin.snoc (α := fun _ => ℂ) p.snd (H.plane s t) :=
      congrArg (fun x : PlaneSpace F (N + 1) => x.snd.ofLp) hw
    obtain ⟨h4, h5⟩ := Fin.snoc_injective2 h3
    refine ⟨planePoint p.fst fun _ => 0, ⟨(h1 _).1 ?_, fun k => k.elim0⟩, v, hv, s, t, hs, ?_⟩
    · rw [h4]
      exact hp
    · refine WithLp.ofLp_injective 2 (Prod.ext h2 (WithLp.ofLp_injective 2 (funext fun l => ?_)))
      rw [Subsingleton.elim l 0]
      exact h5
  · rintro ⟨p, ⟨hp, -⟩, v, hv, s, t, hs, rfl⟩
    refine ⟨_, (h1 _).2 hp, v, hv, s, t, hs, ?_⟩
    rw [update_corner_last]
    rfl

/-- **In the other directions** a handle is far out a bundle of spheres over the edges. -/
theorem IsHandle.exists_edgeSet_handleSet (h : IsHandle η H) (hη : 0 < η) {n : ℕ} (hn : 1 ≤ n)
    {c : Fin (2 * n) → ℂ} (hc : Injective c) {j : Fin (2 * n)} (hj : c j = 0) :
    ∃ ρ₀, ∀ {N : ℕ} {V : Set (PlaneSpace (Slice n) N)}, V ⊆ overPlanes (fibre n c) N →
      ∀ {ρ : ℝ}, ρ₀ ≤ ρ → ∀ (ε : Bool) (S : Fin (N + 1) → Bool) (k : Fin N),
        edgeSet ρ (handleSet ε η H (strandProjection c j) (strandChart c j) V) S k.castSucc =
          arcPlanes c j (-η ^ 2) 0 (sideArc (S (Fin.last N) == ε) η)
            (edgeSet ρ V (fun l => S l.castSucc) k) := by
  obtain ⟨R, hR, h1⟩ := h.exists_far
  refine ⟨2 * R, fun {N V} hV {ρ} hρ ε S k => ?_⟩
  have hP : ∀ p ∈ V, (strandProjection c j p.fst).trace = 1 ∧
      (strandProjection c j p.fst).det = 0 := fun p hp => strandProjection_spec hn hc hj (hV hp)
  have hρ' : 0 < ρ := by linarith
  have hs (z : ℂ) : -((if ε then 1 else -1) * ((if S (Fin.last N) then -1 else 1) * z)) =
      (if S (Fin.last N) == ε then 1 else -1) * z := by
    cases ε <;> cases S (Fin.last N) <;> simp
  ext w
  change planePoint w.fst (update (corner ρ S) k.castSucc (w.snd 0)) ∈
    handleSet ε η H (strandProjection c j) (strandChart c j) V ↔ _
  rw [update_corner_castSucc, h.mem_handleSet_iff hP]
  simp only [snocPoint_eq_planePoint_iff, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨p, hp, u, s, t, hst, m, hm, h2, h4, h5⟩
    have h7 : R ≤ |s| := by
      have h6 := h.norm_plane_le s t
      rw [h5, norm_corner hρ'.le] at h6
      linarith
    obtain ⟨b, h8, h9⟩ := (h1 s h7 u hst.1).1 t hst
    obtain rfl : b = S (Fin.last N) := by
      rw [h8, corner] at h5
      have h10 := congrArg Complex.re h5
      have h11 := congrArg Complex.im h5
      cases b <;> cases h12 : S (Fin.last N) <;> simp [h12, hρ'.ne] at h10 h11 ⊢
    rw [h9, hs] at hm
    refine ⟨planePoint p.fst w.snd, ?_, m, mem_arcMatrices_iff.2 ⟨_, (mem_sideArc_iff_height hη).2
      ⟨u, hst.1, rfl⟩, hm⟩, WithLp.ofLp_injective 2 (Prod.ext h2.symm rfl)⟩
    have h10 : planePoint p.fst (update (corner ρ fun l => S l.castSucc) k (w.snd 0)) = p :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (WithLp.ofLp_injective 2 (funext fun l => (h4 l).symm)))
    exact (congrArg (· ∈ V) h10).mpr hp
  · rintro ⟨z, hz, m, hm, rfl⟩
    obtain ⟨_, hx, hm⟩ := mem_arcMatrices_iff.1 hm
    obtain ⟨u, hu, rfl⟩ := (mem_sideArc_iff_height hη).1 hx
    have h2 : R ≤ |ρ / 2| := by
      rw [abs_of_pos (by linarith)]
      linarith
    obtain ⟨t, h3, h4, h5⟩ := (h1 _ h2 u hu).2 (S (Fin.last N))
    refine ⟨_, hz, u, _, t, h3, m, ?_, rfl, fun k => rfl, ?_⟩
    · rwa [h5, hs]
    · rw [h4, corner]
      split_ifs <;> push_cast <;> ring

end SymplecticKhovanov
