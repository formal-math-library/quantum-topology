/-
Strings that thread the loop of a two-cell.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VertexIdentities
import Canon.Lemmas.LatticeConjectures.Modular.KirbyColour
import Canon.Lemmas.FurtherTheorems.WalkerWang.CrossedBend
import Canon.Lemmas.FurtherTheorems.WalkerWang.PathLoop

/-!
# Strings that thread two-cells

A string along a path that steps once over the loop of a two-cell passes once through this loop. So
two loops round it, one of them summed over all labels with their dimensions, can be made into one
and the value of a small loop round the string. If the braiding is nondegenerate, then these values
cancel in the operator of the two-cell: the string violates the two-cell.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.sum_qdim_loop_mul_op_mul_loop`
* `FurtherNotions.BoundaryStrings.StringPath.plaquetteOp_mul_op_mul_plaquetteOp`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.RegularModel
  FurtherTheorems.WalkerWang FurtherNotions.WalkerWang

universe u

namespace FurtherTheorems.WalkerWang

/-- Let `W` be elements of an algebra that leave scalars behind an element `x` when they are
multiplied by their sum with weights. If the weighted sum of these scalars is zero, then so is the
product of `x` with the sum on both sides. -/
theorem smul_sum_mul_mul_smul_sum_eq_zero {M A : Type*} [Fintype M] [Ring A] [Algebra ℂ A]
    {d c : M → ℂ} {W : M → A} {x : A} (κ : ℂ)
    (h : ∀ t, ∑ u, d u • (W t * x * W u) = c t • ∑ u, d u • (x * W u))
    (h₀ : ∑ t, d t * c t = 0) : (κ • ∑ t, d t • W t) * x * (κ • ∑ u, d u • W u) = 0 := by
  have h₁ : (∑ t, d t • W t) * x * ∑ u, d u • W u = ∑ t, d t • ∑ u, d u • (W t * x * W u) := by
    simp only [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, h₁, h, smul_smul, ← Finset.sum_smul, h₀, zero_smul,
    smul_zero]

/-- The values of the small loops round a string other than the unit, weighted by their dimensions,
cancel if the braiding is nondegenerate. -/
theorem sum_qdim_mul_loopValue {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    {B : T.Braiding} (hB : B.IsNondegenerate) (σ : Bool) {x : M} (hx : x ≠ T.one) :
    ∑ t, (T.qdim t : ℂ) * loopValue B σ x t = 0 := by
  have h := (sum_qdim_mul_hopfChar B hB x).trans (if_neg hx)
  cases σ
  · have h' := congrArg star h
    simp only [hopfChar, monodromyPhase] at h'
    simpa [loopValue, Braiding.monodromy] using h'
  · exact h

end FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Γ : CombinatorialMapB D V E F} {b : {dir : E → D // Γ.IsBranching dir}}
  {P Q : Type*} {K : PlaquetteCurves Γ Q} {C : StringPath K}

omit [Fintype V] [Fintype E] in
/-- The labels in a non-zero tensor of a string where the string passes. -/
theorem exists_eq_some_of_tensor_ne_zero {s : M} {A : D → (Σ a b c, T.V a b c) → Prop} {v : V}
    {ℓ' ℓ : T.LocalConfig Γ v} {g : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c)}
    (h : C.tensor T B b s A v ℓ' ℓ g ≠ 0) {q : Bool × Γ.SidePoint K.mid K.corner}
    (hq : q ∈ C.passes) (d : {d // Γ.vert d = v}) (hd : q.2.1 = d.1) :
    ∃ j, g d = some j ∧ j.1 = s ∧ ℓ.1 d = junctionOld (C.along b (Γ.edge d.1)) j ∧
      ℓ'.1 d = junctionNew (C.along b (Γ.edge d.1)) j := by
  obtain ⟨n, hn, hnd, rfl⟩ : ∃ n < C.visitCount,
      (d.1 = (C.entryPoint n).1 ∨ d.1 = (K.exitPoint (C.entryPoint n)).1) ∧
        Γ.vert (C.entryPoint n).1 = v := by
    obtain ⟨n, hn, rfl | rfl⟩ := hq
    · exact ⟨n, hn, Or.inl hd.symm, (congrArg _ hd).trans d.2⟩
    · exact ⟨n, hn, Or.inr hd.symm,
        (K.vert_exitPoint (C.entryPoint_side n)).symm.trans ((congrArg _ hd).trans d.2)⟩
  have h₁ := labels_of_tensor_ne_zero h d
  obtain ⟨j, hj⟩ : ∃ j, g d = some j := by
    rw [tensor_vert_entryPoint hn] at h
    obtain ⟨-, -, j', j, -, -, hb, -⟩ := exists_of_passTensor_ne_zero h
    rw [hb, passBond]
    split_ifs with h₂ h₃
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩, absurd hnd (not_or.2 ⟨h₂, h₃⟩)]
  have h₂ := h₁.2 j hj
  have h₃ := h₂.2 (C.mem_vertices_iff.2 ⟨n, hn, rfl⟩)
  exact ⟨j, hj, h₃.1, h₃.2, h₂.1⟩

variable {S : Γ.PlaquetteSystem P}
  {f : ∀ d c top, Fin (Γ.sidePoints (ofSystem S).mid (ofSystem S).corner d c top) ↪o
    Fin (Γ.sidePoints K.mid K.corner d c top)} {i : P → Q}
  (hchord : ∀ x, mapPoint f ((ofSystem S).chord x) = K.chord (mapPoint f x))
  (hjoin : ∀ x, mapPoint f (joinPoint x) = joinPoint (mapPoint f x))
  (hstart : ∀ p, mapPoint f ((ofSystem S).start p) = K.start (i p)) {p : P}
  (hs : C.source ∉ plaquetteVertices Γ S p) (ht : C.target ∉ plaquetteVertices Γ S p)
include hchord hjoin hstart hs ht

omit [Fintype E] [DecidableEq E] in
/-- The labels of a string and a loop on an edge that both run along. -/
theorem labels_of_mulTensor_loopTensor_ne_zero {s t : M} {A : D → (Σ a b c, T.V a b c) → Prop}
    {v : V} {ℓ'' ℓ : T.LocalConfig Γ v}
    {Y : {d // Γ.vert d = v} → Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)}
    (h : mulTensor Γ (C.tensor T B b s A) (T.loopTensor B Γ b S p t) v ℓ'' ℓ Y ≠ 0)
    {d : {d // Γ.vert d = v}} {a k : Σ a b c, T.V a b c} (hd : Y d = (some a, some k)) :
    ∃ q ∈ track {x | x ∈ K.loop (i p)}, ∃ q' ∈ C.passes, q'.2.1 = q.2.1 ∧
      Γ.edge q.2.1 = Γ.edge d.1 ∧ a.1 = s ∧ k.1 = t ∧
        junctionOld (runsAlong Γ b q'.1 q.2.1) a = junctionNew (runsAlong Γ b q.1 q.2.1) k := by
  have hP : IsTrack (track {x | x ∈ K.loop (i p)}) := isTrack_loop hchord hjoin hstart
    (fun p x hx y hy h₁ h₂ h₃ => S.eq_of_edge_eq hx hy h₁ h₂ h₃) p
  by_cases hv : v ∈ plaquetteVertices Γ S p
  · by_cases hv' : v ∈ C.vertices
    · obtain ⟨n, hn, rfl⟩ := C.mem_vertices_iff.1 hv'
      obtain ⟨m, -, hm⟩ := (ofSystem S).mem_plaquetteVertices_iff_exists_entryPoint.1 hv
      have h' := isPass_loopTensor (T := T) (B := B) (b := b) hchord hjoin hstart t
        ((ofSystem S).entryPoint_mem_loop p m) ((ofSystem S).entryPoint_side p m)
      rw [hm] at h'
      obtain ⟨q, hq, q', hq', h₁, h₂, h₃, h₄, h₅⟩ := h'.labels_mulTensor hP.1 C.passesOnce
        (isPass_tensor hn s A) h hd
      exact ⟨q, hq, q', hq', h₂.trans h₁.symm, congrArg _ h₁, h₃, h₄, h₁ ▸ h₅⟩
    · have h' := tensor_eq_ite (T := T) (B := B) (b := b) s A hv' (fun h => hs (h ▸ hv))
        fun h => ht (h ▸ hv)
      rw [mulTensor_of_left h'] at h
      have := (ite_ne_right_iff.1 h).1 d
      simp [hd] at this
  · have h' : ∀ ℓ' ℓ g, T.loopTensor B Γ b S p t v ℓ' ℓ g =
        if ℓ' = ℓ ∧ ∀ d, g d = none then 1 else 0 := fun _ _ _ => if_neg hv
    rw [mulTensor_of_right h'] at h
    have := (ite_ne_right_iff.1 h).1 d
    simp [hd] at this

variable (hC : ∀ x ∈ C.start :: C.inner, x ∉ K.loop (i p) ∧ K.chord x ∉ K.loop (i p))
include hC

omit [Fintype V] [Fintype E] hs in
/-- Where a string steps over the loop of a two-cell, the exchanges at the two ends of the edge make
a crossing. -/
theorem exists_isCrossing {n : ℕ} (hn : n < C.visitCount) (hc : C.Crosses (i p) n) (s : M) :
    (true, C.entryPoint (n + 1)) ∈ C.passes ∧ ∃ x ∈ S.loop p, x.2.1 = false ∧
      Γ.edge x.1 = Γ.edge (C.entryPoint (n + 1)).1 ∧ ∃ s' σ, (s' = s ∨ s' = T.dual s) ∧ ∀ t,
        IsCrossing (bondGauge B) (entryAlong Γ b S x) x.2.2.1 (C.along b (Γ.edge x.1)) s t
          (loopValue B σ s' t) fun y y' => ∑ z,
            trackExchange B b t s (track {x | x ∈ K.loop (i p)}) C.passes x.1 y z *
              trackExchange B b t s (track {x | x ∈ K.loop (i p)}) C.passes (Γ.flip x.1) y' z := by
  have hP : IsTrack (track {x | x ∈ K.loop (i p)}) := isTrack_loop hchord hjoin hstart
    (fun p x hx y hy h₁ h₂ h₃ => S.eq_of_edge_eq hx hy h₁ h₂ h₃) p
  have hloop := loop_subsystem hchord hjoin hstart p
  obtain ⟨y, hy, hy0, hyd, -⟩ := id hc
  obtain ⟨e, he⟩ := (exists_mem_track_loop_iff hy0).2 hy
  have hv : (true, C.entryPoint (n + 1)) ∈ C.passes := by
    rcases Nat.lt_or_ge (n + 1) C.visitCount with h | h
    · exact ⟨n + 1, h, Or.inl rfl⟩
    · refine absurd ?_ ht
      have h₁ := (vert_mem_of_mem_track hP he).1
      obtain h : n + 1 = C.visitCount := by omega
      rwa [hyd, h, C.entryPoint_visitCount, ← C.target_eq,
        plaquetteVertices_subsystem hchord hjoin hstart] at h₁
  have ho : C.along b (Γ.edge y.1) = runsAlong Γ b true y.1 := by
    rw [hyd]
    exact C.along_entryPoint b hn
  obtain ⟨top, σ, h⟩ := exists_trackExchange_eq (B := B) (b := b) hP (C.ne_of_mem_passes hC) hn hv
    he hyd
  simp only [hc, decide_true, Bool.xor_true] at h
  have hx' : ∀ x : Γ.SidePoint S.mid S.corner, entryAlong Γ b S x = runsAlong Γ b true x.1 :=
    fun x => (Bool.true_xor _).symm
  have hex : ∀ z ∈ K.loop (i p), ∃ x ∈ S.loop p, x.1 = z.1 ∧ x.2.1 = z.2.1 := by
    intro z hz
    rw [hloop, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact ⟨x, hx, rfl, rfl⟩
  refine ⟨hv, ?_⟩
  cases e
  · obtain ⟨x, hx, hx1, hx0⟩ := hex (joinPoint y) he.2
    replace hx1 := hx1.trans (joinPoint_dart_of_mid hy0)
    refine ⟨x, hx, hx0.trans ((joinPoint_side y).trans hy0),
      (congrArg _ hx1).trans ((Γ.edge_flip_apply _).trans (congrArg _ hyd)), T.dual s, σ,
      Or.inr rfl, fun t => ?_⟩
    obtain ⟨h₁, h₂⟩ := h s t
    generalize x.2.2.1 = h₀
    have key := @isCrossing_endExchange M _ _ T B s t false (runsAlong Γ b false y.1) top h₀ (!σ)
    simp only [Bool.not_not, Bool.not_false, cond_false] at key h₂
    have hr : runsAlong Γ b true (Γ.flip y.1) = runsAlong Γ b false y.1 :=
      runsAlong_flip b false y.1
    have hb : runsAlong Γ b true y.1 = (runsAlong Γ b false y.1 ^^ true) := by simp [runsAlong]
    rw [hx', hx1, Γ.flip_flip, Γ.edge_flip_apply, ho, h₁, h₂, hr, hb]
    exact @key
  · obtain ⟨x, hx, hx1, hx0⟩ := hex y he.2
    refine ⟨x, hx, hx0.trans hy0, congrArg _ (hx1.trans hyd), s, !σ, Or.inl rfl, fun t => ?_⟩
    obtain ⟨h₁, h₂⟩ := h s t
    generalize x.2.2.1 = h₀
    have key := @isCrossing_endExchange M _ _ T B s t true (runsAlong Γ b true y.1) top h₀ σ
    rw [Bool.not_true, Bool.xor_false, cond_true] at key
    rw [hx', hx1, ho, h₁, h₂]
    exact @key

/-- **A string that threads a two-cell.** If it steps over the loop of the two-cell exactly once,
then two loops round it, one of them summed over all labels, make one loop and the value of a small
loop round the string. -/
theorem sum_qdim_loop_mul_op_mul_loop {n : ℕ} (hn : n < C.visitCount) (hc : C.Crosses (i p) n)
    (huniq : ∀ m < C.visitCount, C.Crosses (i p) m → m = n) (s : M) :
    ∃ s' σ, (s' = s ∨ s' = T.dual s) ∧ ∀ t,
      ∑ u, (T.qdim u : ℂ) • (T.walkerWangLoopOp B Γ b S p t * C.op T B b s *
        T.walkerWangLoopOp B Γ b S p u) =
      loopValue B σ s' t •
        ∑ u, (T.qdim u : ℂ) • (C.op T B b s * T.walkerWangLoopOp B Γ b S p u) := by
  classical
  obtain ⟨hv, x, hx, hx0, hxe, s', σ, hs', hK⟩ := exists_isCrossing (B := B) (b := b) hchord hjoin
    hstart ht hC hn hc s
  refine ⟨s', σ, hs', fun t => ?_⟩
  have hP : IsTrack (track {x | x ∈ K.loop (i p)}) := isTrack_loop hchord hjoin hstart
    (fun p x hx y hy h₁ h₂ h₃ => S.eq_of_edge_eq hx hy h₁ h₂ h₃) p
  rw [C.op_eq_tensorNetwork]
  refine sum_qdim_loop_mul_string_mul_loop hx hx0 (o' := C.along b (Γ.edge x.1)) ?_
    (Finset.mem_univ _)
    (mulTensor_loopTensor_eq hchord hjoin hstart hs ht hC s t _) (ω := fun e y =>
      if ∃ q ∈ track {x | x ∈ K.loop (i p)}, ∃ q' ∈ C.passes, q'.2.1 = q.2.1 ∧ Γ.edge q.2.1 = e ∧
        y.1.1 = s ∧ y.2.1 = t ∧
          junctionOld (runsAlong Γ b q'.1 q.2.1) y.1 = junctionNew (runsAlong Γ b q.1 q.2.1) y.2
      then 1 else 0) ?_ ?_ (isBondGauge_bondGauge B) (fusesAtVisits B S.trivalent S)
    (determinesLabels_tensor s _) (hK t)
  · intro v ℓ' ℓ g hg d hd
    rw [← hd]
    have he := C.entryPoint_succ_dart hn
    rcases (Γ.edge_eq_iff _ _).1 (hd.trans hxe) with h | h
    · exact exists_eq_some_of_tensor_ne_zero hg hv d h
    · refine exists_eq_some_of_tensor_ne_zero hg (q := (false, K.exitPoint (C.entryPoint n)))
        ⟨n, hn, Or.inr rfl⟩ d ?_
      rw [← Γ.flip_flip d.1, ← h, he, Γ.flip_flip]
  · intro d _ hd y y'
    have h₃ := sum_trackExchange_mul (B := B) (b := b) hP (C.ne_of_mem_passes hC) ?_ ?_ s t d
      (fun m hm he hm' => ?_) y y'
    · convert h₃
    · rwa [plaquetteVertices_subsystem hchord hjoin hstart]
    · rwa [plaquetteVertices_subsystem hchord hjoin hstart]
    · obtain rfl := huniq m hm hm'
      exact absurd (he.symm.trans hxe.symm) hd
  · exact fun v ℓ'' ℓ Y hY d a k hd => ⟨Finset.mem_univ _,
      if_pos (labels_of_mulTensor_loopTensor_ne_zero hchord hjoin hstart hs ht hY hd)⟩

/-- **A string violates the two-cells that it threads** if the braiding is nondegenerate. -/
theorem plaquetteOp_mul_op_mul_plaquetteOp (hB : B.IsNondegenerate) {n : ℕ} (hn : n < C.visitCount)
    (hc : C.Crosses (i p) n) (huniq : ∀ m < C.visitCount, C.Crosses (i p) m → m = n) {s : M}
    (hs₁ : s ≠ T.one) :
    (ofSystem S).plaquetteOp T B b p * C.op T B b s * (ofSystem S).plaquetteOp T B b p = 0 := by
  obtain ⟨s', σ, hs', h⟩ := sum_qdim_loop_mul_op_mul_loop (T := T) (B := B) (b := b) hchord hjoin
    hstart hs ht hC hn hc huniq s
  have hs₂ : s' ≠ T.one := by
    rcases hs' with rfl | rfl
    · exact hs₁
    · exact fun h => hs₁ (by rw [← T.dual_dual s, h, dual_vacuum])
  simp only [PlaquetteCurves.plaquetteOp, loopOp_ofSystem]
  exact smul_sum_mul_mul_smul_sum_eq_zero _ h (sum_qdim_mul_loopValue hB σ hs₂)

end FurtherNotions.BoundaryStrings.StringPath
