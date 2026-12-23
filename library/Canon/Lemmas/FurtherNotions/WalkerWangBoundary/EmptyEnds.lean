/-
Ground states of the Walker–Wang model with two empty vertices.
-/
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem
import Canon.Lemmas.LatticeConjectures.WalkerWang.VertexCommute
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EdgeProbability

/-!
# Ground states with two empty vertices

When the curves of the two-cells run along every edge at most once, the part of a ground state in
which all edges at a given vertex are empty does not vanish, and neither does the part with two
empty vertices if no two-cell passes both.

## Main definitions

* `FurtherNotions.WalkerWang.emptyPart`: the part of a state in which the edges at a vertex are empty.

## Main results

* `FurtherNotions.WalkerWang.emptyPart_ne_zero`: one vertex.
* `FurtherNotions.WalkerWang.emptyPart_emptyPart_ne_zero`: two vertices.
-/

-- the steps act on states and pairs of junctions, whose types need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} (B : T.Braiding) {P : Type*}
  {L : PlaquetteCurves Γ P} (b : {dir : E → D // Γ.IsBranching dir}) {p : P}

variable (Γ T) in
/-- The part of a state in which all edges at the vertex `v` are empty. -/
noncomputable def emptyPart (v : V) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c => if ∀ d, Γ.vert d = v → T.dartLabel Γ c d = T.one then 1 else 0)

/-- The amplitudes of the part with an empty vertex. -/
theorem emptyPart_apply (v : V) (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    emptyPart Γ T v x c = if ∀ d, Γ.vert d = v → T.dartLabel Γ c d = T.one then x c else 0 := by
  simp [emptyPart, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- A plaquette operator commutes with every function of the labels of edges that its curve does
not run along. -/
theorem commute_plaquetteOp_diagonal {f : ((x : E ⊕ V) → T.SiteBasis Γ x) → ℂ}
    (hf : ∀ c c', (∀ e, (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) →
      T.dartLabel Γ c' (b.1 e) = T.dartLabel Γ c (b.1 e)) → f c' = f c) :
    Commute (L.plaquetteOp T B b p) (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal f)) := by
  rw [Commute, SemiconjBy]
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  simp only [PlaquetteCurves.plaquetteOp, map_mul, map_smul, map_sum, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  simp only [PlaquetteCurves.loopOp, StarAlgEquiv.symm_apply_apply]
  refine Matrix.ext fun c' c => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  split_ifs with h
  · rw [hf c c' h.1, mul_comm]
  · rw [zero_mul, mul_zero]

variable (T) in
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- At an admissible vertex with two empty edges the third one is empty. -/
theorem dartLabel_eq_one_of_isAdmissibleAt (hΓ : Γ.IsTrivalent)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {d₁ d₂ : D} (hv : Γ.vert d₂ = Γ.vert d₁)
    (hne : d₁ ≠ d₂) (hc : T.IsAdmissibleAt Γ b.1 c (Γ.vert d₁))
    (h₁ : T.dartLabel Γ c d₁ = T.one) (h₂ : T.dartLabel Γ c d₂ = T.one) {d : D}
    (hd : Γ.vert d = Γ.vert d₁) : T.dartLabel Γ c d = T.one := by
  classical
  obtain ⟨r, ⟨hr, hroot⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert d₁)
  obtain ⟨⟨x, y, z, ψ⟩, hx, -⟩ := hc r hr (Or.inl hroot)
  have hone := dual_vacuum T
  have hdual : ∀ a, T.dual a = T.one → a = T.one := fun a ha => by
    rw [← T.dual_dual a, ha, hone]
  have key : (T.dartLabel Γ c r = T.one ∧ T.dartLabel Γ c (Γ.rot r) = T.one →
        T.dartLabel Γ c (Γ.rot (Γ.rot r)) = T.one) ∧
      (T.dartLabel Γ c r = T.one ∧ T.dartLabel Γ c (Γ.rot (Γ.rot r)) = T.one →
        T.dartLabel Γ c (Γ.rot r) = T.one) ∧
      (T.dartLabel Γ c (Γ.rot r) = T.one ∧ T.dartLabel Γ c (Γ.rot (Γ.rot r)) = T.one →
        T.dartLabel Γ c r = T.one) := by
    unfold stateLabels at hx
    split_ifs at hx <;> simp only [Prod.mk.injEq] at hx <;> obtain ⟨rfl, rfl, rfl⟩ := hx
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h.1, h.2] at ψ
      · rw [hone] at ψ
        exact hdual _ (T.vacuum_left _ _ ψ)
      · rw [hone] at ψ
        exact hdual _ (T.vacuum_right _ _ ψ)
      · rw [hone] at ψ
        exact (T.vacuum_left _ _ ψ).symm
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h.1, h.2] at ψ
      · rw [hone] at ψ
        exact T.vacuum_right _ _ ψ
      · rw [hone] at ψ
        exact T.vacuum_left _ _ ψ
      · exact hdual _ (T.vacuum_left _ _ ψ).symm
  have hd' := hΓ.eq_or_eq_or_eq_of_vert_eq (hd.trans hr.symm)
  have h₁' := hΓ.eq_or_eq_or_eq_of_vert_eq hr.symm
  have h₂' := hΓ.eq_or_eq_or_eq_of_vert_eq (hv.trans hr.symm)
  clear hc hv hr hd hx hroot
  rcases hd' with rfl | rfl | rfl <;> rcases h₁' with rfl | rfl | rfl <;>
    rcases h₂' with rfl | rfl | rfl <;> tauto

variable {b} in
omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- An edge is empty when its label is the unit in either direction. -/
theorem dartLabel_dir_eq_one_iff {c : (x : E ⊕ V) → T.SiteBasis Γ x} {d : D} :
    T.dartLabel Γ c (b.1 (Γ.edge d)) = T.one ↔ T.dartLabel Γ c d = T.one := by
  have hd := b.2.1 (Γ.edge d)
  generalize b.1 (Γ.edge d) = x at hd ⊢
  rcases (Γ.edge_eq_iff x d).1 hd with rfl | rfl
  · rfl
  · rw [dartLabel_flip]
    exact ⟨fun h => by rw [h, LatticeConjectures.dual_vacuum],
      fun h => by rw [← T.dual_dual (T.dartLabel Γ c x), h, LatticeConjectures.dual_vacuum]⟩

variable {b} in
omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- If all edges but one at an admissible vertex are empty, then this one is empty too. -/
theorem dartLabel_eq_one_of_forall (hΓ : Γ.IsTrivalent)
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {d₀ : D} (hc : T.IsAdmissibleAt Γ b.1 c (Γ.vert d₀))
    (h : ∀ d, Γ.vert d = Γ.vert d₀ → d ≠ d₀ → T.dartLabel Γ c (b.1 (Γ.edge d)) = T.one) :
    T.dartLabel Γ c (b.1 (Γ.edge d₀)) = T.one := by
  have h1 : Γ.vert (Γ.rot d₀) = Γ.vert d₀ := Γ.vert_rot_apply d₀
  have h2 : Γ.vert (Γ.rot (Γ.rot d₀)) = Γ.vert (Γ.rot d₀) := Γ.vert_rot_apply _
  exact dartLabel_dir_eq_one_iff.2 (dartLabel_eq_one_of_isAdmissibleAt T b hΓ h2
    (hΓ.rot_rot_ne_rot d₀).symm (h1 ▸ hc)
    (dartLabel_dir_eq_one_iff.1 (h _ h1 (hΓ.rot_ne d₀)))
    (dartLabel_dir_eq_one_iff.1 (h _ (h2.trans h1) (hΓ.rot_rot_ne d₀))) h1.symm)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A curve that runs along an edge passes both its ends. -/
theorem vert_mem_plaquetteVertices_of_edge_eq {y : Γ.SidePoint L.mid L.corner} (hy : y ∈ L.loop p)
    (hy0 : y.2.1 = false) {d : D} (h : Γ.edge d = Γ.edge y.1) :
    Γ.vert d ∈ L.plaquetteVertices p := by
  obtain ⟨i, hi, rfl⟩ := L.exists_entryPoint_eq hy hy0
  rcases (Γ.edge_eq_iff d _).1 h with e | e
  · exact L.mem_plaquetteVertices_iff_exists_entryPoint.2 ⟨i, hi, by rw [e]⟩
  · obtain ⟨j, hj, hji⟩ : ∃ j < L.visitCount p, L.nextEntry (L.entryPoint p j) =
        L.entryPoint p i := by
      cases i with
      | zero =>
        exact ⟨L.visitCount p - 1, Nat.sub_lt (L.visitCount_pos p) one_pos, by
          rw [← L.entryPoint_succ, Nat.sub_one_add_one (L.visitCount_pos p).ne',
            L.entryPoint_visitCount, L.entryPoint_zero]⟩
      | succ i => exact ⟨i, by omega, (L.entryPoint_succ p i).symm⟩
    refine L.mem_plaquetteVertices_iff_exists_entryPoint.2 ⟨j, hj, ?_⟩
    rw [← hji, L.nextEntry_dart (L.entryPoint_side p j)] at e
    rw [← L.vert_exitPoint (L.entryPoint_side p j), Γ.flip.injective e]

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
/-- If every leg has a passage, every edge is on a curve. -/
theorem exists_mem_loop_edge_eq (hL : ∀ d, L.HasPassage d) (d : D) :
    ∃ p, ∃ y ∈ L.loop p, y.2.1 = false ∧ Γ.edge y.1 = Γ.edge d := by
  obtain ⟨x, -, hx0, rfl, -⟩ := hL d
  obtain ⟨p, ⟨n, h | h⟩, -⟩ := L.cover x
  · exact ⟨p, x, L.mem_loop_iff_iterate.2 ⟨n, h⟩, hx0, rfl⟩
  · refine ⟨p, joinPoint x, L.mem_loop_iff_iterate.2 ⟨n + 1, ?_⟩, (joinPoint_side x).trans hx0, by
      rw [joinPoint_dart_of_mid hx0, Γ.edge_flip_apply]⟩
    rw [Function.iterate_succ_apply']
    exact (congrArg L.next h).trans (congrArg joinPoint (L.chord_chord x))

/-- A vertex projection commutes with taking the part with a given label on an edge. -/
theorem vertexProj_labelPart (v : V) (e : E) (a : M)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    T.vertexProj Γ b v (labelPart T b e a x) = labelPart T b e a (T.vertexProj Γ b v x) := by
  have h : Commute (T.vertexProj Γ b v) (labelPart T b e a) :=
    (Matrix.commute_diagonal _ _).map (Matrix.toEuclideanCLM (𝕜 := ℂ))
  exact congrArg (fun f => f x) h.eq

/-- A plaquette operator commutes with taking the part with a given label on an edge that its
curve does not run along. -/
theorem plaquetteOp_labelPart {e : E} (he : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ e) (a : M)
    (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :
    L.plaquetteOp T B b p (labelPart T b e a x) = labelPart T b e a (L.plaquetteOp T B b p x) := by
  have h : Commute (L.plaquetteOp T B b p) (labelPart T b e a) :=
    commute_plaquetteOp_diagonal B b fun _ _ h => by rw [h e he]
  exact congrArg (fun f => f x) h.eq

/-- **One empty vertex.** Let the curves run along every edge at most once. If an admissible state
is fixed by the plaquette operators of the curves that pass the vertex `v`, then its part with `v`
empty does not vanish. -/
theorem emptyPart_ne_zero (hL : ∀ d, L.HasPassage d)
    (honce : ∀ q, ∀ x ∈ L.loop q, ∀ y ∈ L.loop q, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y)
    {v : V} {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hw : ∀ v, T.vertexProj Γ b v w = w)
    (hpw : ∀ p, v ∈ L.plaquetteVertices p → L.plaquetteOp T B b p w = w) (h : w ≠ 0) :
    emptyPart Γ T v w ≠ 0 := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L :=
    ⟨{ L with
      once := fun p m n h₁ h₂ h₃ => honce p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
        (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  have hpart : ∀ {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {p}
      {y : Γ.SidePoint S.mid S.corner}, y ∈ (ofSystem S).loop p → y.2.1 = false →
      (∀ v, T.vertexProj Γ b v w = w) → (ofSystem S).plaquetteOp T B b p w = w → w ≠ 0 →
      labelPart T b (Γ.edge y.1) T.one w ≠ 0 := by
    intro w p y hy hy0 hw hp h h0
    have hn := norm_labelPart_sq B b hy hy0
      (fun x hx hx0 hxy => honce p x hx y hy hx0 hy0 hxy) hw hp T.one
    rw [h0, norm_zero, zero_pow two_ne_zero] at hn
    exact (mul_pos (div_pos (pow_pos (T.qdim_pos _) 2) (Finset.sum_pos
      (fun s _ => pow_pos (T.qdim_pos s) 2) ⟨T.one, Finset.mem_univ _⟩))
        (pow_pos (norm_pos_iff.2 h) 2)).ne hn
  have hcurve : ∀ d, ∃ p, Γ.vert d ∈ (ofSystem S).plaquetteVertices p ∧
      ∃ y ∈ (ofSystem S).loop p, y.2.1 = false ∧ Γ.edge y.1 = Γ.edge d := fun d => by
    obtain ⟨p, y, hy, hy0, he⟩ := exists_mem_loop_edge_eq hL d
    exact ⟨p, vert_mem_plaquetteVertices_of_edge_eq hy hy0 he.symm, y, hy, hy0, he⟩
  obtain ⟨d, rfl⟩ := Γ.vert_surjective v
  obtain ⟨p, hp, -⟩ := hcurve d
  obtain ⟨i, -, hi⟩ := (ofSystem S).mem_plaquetteVertices_iff_exists_entryPoint.1 hp
  have hx := (ofSystem S).entryPoint_mem_loop p i
  have hx0 := (ofSystem S).entryPoint_side p i
  generalize (ofSystem S).entryPoint p i = x at hi hx hx0
  obtain ⟨d₃, hd₃, h₁, h₂⟩ : ∃ d₃, Γ.vert d₃ = Γ.vert x.1 ∧ d₃ ≠ x.1 ∧ d₃ ≠ (S.exitPoint x).1 := by
    by_cases h : Γ.rot x.1 = (S.exitPoint x).1
    · exact ⟨Γ.rot (Γ.rot x.1), Γ.vert_rot_pow_apply x.1 2, S.trivalent.rot_rot_ne _,
        h ▸ S.trivalent.rot_rot_ne_rot _⟩
    · exact ⟨Γ.rot x.1, Γ.vert_rot_pow_apply x.1 1, S.trivalent.rot_ne _, h⟩
  obtain ⟨p₃, hp₃, y, hy, hy0, hye⟩ := hcurve d₃
  have hw₃ := hpart hy hy0 hw (hpw p₃ (by rwa [← hi, ← hd₃])) h
  rw [hye] at hw₃
  have hw₁ := hpart hx hx0 (fun v => by rw [vertexProj_labelPart, hw])
    (by rw [plaquetteOp_labelPart B b fun z hz hz0 =>
      (S.edge_ne_of_dart_ne S.trivalent hx hz hx0 hz0 hd₃ h₁ h₂).symm, hpw p hp]) hw₃
  obtain ⟨c, hc⟩ := not_forall.1 fun h => hw₁ (PiLp.ext h)
  rw [labelPart_apply, labelPart_apply] at hc
  obtain ⟨he₁, hc⟩ := ite_ne_right_iff.1 hc
  obtain ⟨he₃, hc⟩ := ite_ne_right_iff.1 hc
  have hone : ∀ d, T.dartLabel Γ c (b.1 (Γ.edge d)) = T.one → T.dartLabel Γ c d = T.one := by
    intro d h
    rcases (Γ.edge_eq_iff (b.1 (Γ.edge d)) d).1 (b.2.1 _) with e | e
    · rwa [e]
    · rw [e, dartLabel_flip, h, dual_vacuum]
  have hadm : T.IsAdmissibleAt Γ b.1 c (Γ.vert x.1) := by
    have h := congrArg (fun f => f c) (hw (Γ.vert x.1))
    by_contra hn
    simp [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, hn] at h
    exact hc h.symm
  intro h0
  have h := emptyPart_apply (T := T) (Γ := Γ) (Γ.vert d) w c
  rw [h0, if_pos fun d' hd' => dartLabel_eq_one_of_isAdmissibleAt T b S.trivalent hd₃ (Ne.symm h₁)
    hadm (hone _ he₁) (hone _ he₃) (hd'.trans hi.symm)] at h
  exact hc h.symm

/-- **Two empty vertices.** Let the curves run along every edge at most once, and none of them pass
both `u` and `v`. Then the part of a ground state with `u` and `v` empty does not vanish. -/
theorem emptyPart_emptyPart_ne_zero (hL : ∀ d, L.HasPassage d)
    (honce : ∀ q, ∀ x ∈ L.loop q, ∀ y ∈ L.loop q, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y)
    {u v : V} (huv : ∀ p, u ∉ L.plaquetteVertices p ∨ v ∉ L.plaquetteVertices p)
    {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hw : w ∈ L.groundSpace T B b)
    (h : w ≠ 0) : emptyPart Γ T u (emptyPart Γ T v w) ≠ 0 := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe] at hw
  refine emptyPart_ne_zero B b hL honce (fun z => ?_) (fun p hp => ?_)
    (emptyPart_ne_zero B b hL honce hw.1 (fun p _ => hw.2 p) h)
  · have h : Commute (T.vertexProj Γ b z) (emptyPart Γ T v) :=
      (Matrix.commute_diagonal _ _).map (Matrix.toEuclideanCLM (𝕜 := ℂ))
    exact (congrArg (fun f => f w) h.eq).trans (congrArg (emptyPart Γ T v) (hw.1 z))
  · have h : Commute (L.plaquetteOp T B b p) (emptyPart Γ T v) := by
      refine commute_plaquetteOp_diagonal B b fun c c' h =>
        if_congr (forall₂_congr fun d hd => ?_) rfl rfl
      have hc := h (Γ.edge d) fun x hx hx0 he =>
        (huv p).elim (· hp) (· (hd ▸ vert_mem_plaquetteVertices_of_edge_eq hx hx0 he.symm))
      rcases (Γ.edge_eq_iff (b.1 (Γ.edge d)) d).1 (b.2.1 _) with e | e
      · rw [e, hc]
      · rw [e, dartLabel_flip, dartLabel_flip, hc]
    exact (congrArg (fun f => f w) h.eq).trans (congrArg (emptyPart Γ T v) (hw.2 p))

end FurtherNotions.WalkerWang
