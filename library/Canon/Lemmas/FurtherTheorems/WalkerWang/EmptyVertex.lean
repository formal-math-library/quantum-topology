/-
States without excitations at a vertex of a Walker–Wang model.
-/
import Canon.Lemmas.FurtherNotions.BoundaryStrings.DefectEnergy
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EmptyEnds

/-!
# States without excitations at a vertex

If the curve of a two-cell runs along every edge at most once, then its strings do not depend on the
point at which it starts. So the labels of an edge have their probabilities in every state that is
fixed by the operator of a two-cell at the edge, whatever the state is elsewhere, and a state that
violates no term at a vertex has a configuration in which all edges there are empty.

## Main results

* `FurtherTheorems.WalkerWang.plaquetteOp_restart`: the start of a curve does not matter.
* `FurtherTheorems.WalkerWang.emptyPart_ne_zero_of_plaquetteOp`: states without excitations at a
  vertex.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang

namespace FurtherTheorems.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {T : FusionTheory M} (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

/-- **The start of a curve does not matter** for its strings, if it runs along every edge at most
once. -/
theorem plaquetteOp_restart (S : Γ.PlaquetteSystem P) {start' : P → Γ.SidePoint S.mid S.corner}
    (hmid : ∀ p, (start' p).2.1 = false)
    (hfwd : ∀ p, ∃ n, (ofSystem S).next^[n] ((ofSystem S).start p) = start' p) (p : P) :
    ((ofSystem S).restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl).plaquetteOp T B b p =
      (ofSystem S).plaquetteOp T B b p := by
  let L' := (ofSystem S).restart start' hmid fun p => (hfwd p).imp fun _ => Or.inl
  have hloop q (x : Γ.SidePoint S.mid S.corner) : x ∈ L'.loop q ↔ x ∈ (ofSystem S).loop q :=
    L'.mem_loop_iff_iterate.trans (((ofSystem S).exists_iterate_next_iff (hfwd q) x).trans
      (ofSystem S).mem_loop_iff_iterate.symm)
  let S' : Γ.PlaquetteSystem P := { L' with
    once := fun q m n h₁ h₂ h₃ => S.eq_of_edge_eq
      ((hloop q _).1 (L'.mem_loop_iff_iterate.2 ⟨m, rfl⟩))
      ((hloop q _).1 (L'.mem_loop_iff_iterate.2 ⟨n, rfl⟩)) h₁ h₂ h₃ }
  have key s : (ofSystem S').loopOp T B b p s = (ofSystem S).loopOp T B b p s := by
    rw [RegularModel.loopOp_ofSystem, RegularModel.loopOp_ofSystem,
      walkerWangLoopOp_eq_tensorNetwork S.trivalent, walkerWangLoopOp_eq_tensorNetwork S.trivalent]
    refine congrArg _ (funext fun v => funext fun ℓ' => funext fun ℓ => funext fun g => ?_)
    by_cases hv : v ∈ plaquetteVertices Γ S p
    · obtain ⟨i, ⟨hi, rfl⟩, -⟩ := existsUnique_visit S.trivalent hv
      obtain ⟨j, hj, h⟩ := S'.exists_entryPoint_eq (p := p) (x := S.entryPoint p i)
        ((hloop p _).2 (S.entryPoint_mem_loop p i)) (S.entryPoint_side p i)
      have h' := loopTensor_vert_entryPoint (T := T) (B := B) (b := b) S.trivalent hj s
      rw [h] at h'
      exact (h' ℓ' ℓ g).trans (loopTensor_vert_entryPoint S.trivalent hi s ℓ' ℓ g).symm
    · have hv' : v ∉ plaquetteVertices Γ S' p := fun h => hv <| by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨x, (hloop p x).1 hx, rfl⟩)
      rw [FusionTheory.loopTensor, FusionTheory.loopTensor, if_neg hv, if_neg hv']
  have h : (ofSystem S').plaquetteOp T B b p = (ofSystem S).plaquetteOp T B b p := by
    simp only [PlaquetteCurves.plaquetteOp, key]
  exact h

/-- An edge that a two-cell passes once is empty with positive probability in every state that the
operator of the two-cell fixes. -/
theorem labelPart_one_ne_zero (S : Γ.PlaquetteSystem P) {p : P} {y : Γ.SidePoint S.mid S.corner}
    (hy : y ∈ (ofSystem S).loop p) (hy0 : y.2.1 = false)
    {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hw : (ofSystem S).plaquetteOp T B b p w = w) (h0 : w ≠ 0) :
    labelPart T b (Γ.edge y.1) T.one w ≠ 0 := by
  classical
  have hm q : (Function.update S.start p y q).2.1 = false := by
    by_cases h : q = p
    · subst h
      rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact S.start_mid q
  have hfwd q : ∃ n, (ofSystem S).next^[n] ((ofSystem S).start q) =
      Function.update S.start p y q := by
    by_cases h : q = p
    · subst h
      rw [Function.update_self]
      exact (ofSystem S).mem_loop_iff_iterate.1 hy
    · rw [Function.update_of_ne h]
      exact ⟨0, rfl⟩
  let L' := (ofSystem S).restart (Function.update S.start p y) hm fun q =>
    (hfwd q).imp fun _ => Or.inl
  have hs : L'.start p = y := by
    change Function.update S.start p y p = y
    exact Function.update_self ..
  have hn := norm_labelPart_sq_start B b (L := L') (p := p) (fun x hx h₁ h₂ => ?_)
    ((DFunLike.congr_fun (plaquetteOp_restart B b S hm hfwd p) w).trans hw) T.one
  · rw [hs] at hn
    intro h
    rw [h, norm_zero, zero_pow two_ne_zero] at hn
    exact (mul_pos (div_pos (pow_pos (T.qdim_pos _) 2) (Finset.sum_pos
      (fun s _ => pow_pos (T.qdim_pos s) 2) ⟨T.one, Finset.mem_univ _⟩))
        (pow_pos (norm_pos_iff.2 h0) 2)).ne hn
  · rw [hs] at h₂ ⊢
    refine S.eq_of_edge_eq ?_ hy h₁ hy0 h₂
    have h := L'.mem_loop_iff_iterate.1 hx
    exact (ofSystem S).mem_loop_iff_iterate.2
      (((ofSystem S).exists_iterate_next_iff (hfwd p) x).1 h)

/-- **A state without excitations at a vertex** has a configuration in which all edges at this
vertex are empty, whatever terms it violates elsewhere. -/
theorem emptyPart_ne_zero_of_plaquetteOp {L : PlaquetteCurves Γ P} (hL : ∀ d, L.HasPassage d)
    (once : ∀ q, ∀ x ∈ L.loop q, ∀ y ∈ L.loop q, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y)
    {v : V} {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hw : ∀ p, v ∈ L.plaquetteVertices p → L.plaquetteOp T B b p w = w) (h0 : w ≠ 0) :
    emptyPart Γ T v w ≠ 0 := by
  obtain ⟨S, rfl⟩ : ∃ S : Γ.PlaquetteSystem P, ofSystem S = L := ⟨{ L with
    once := fun p m n h₁ h₂ h₃ => once p _ (L.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (L.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }, rfl⟩
  have hcurve d : ∃ p, Γ.vert d ∈ (ofSystem S).plaquetteVertices p ∧
      ∃ y ∈ (ofSystem S).loop p, y.2.1 = false ∧ Γ.edge y.1 = Γ.edge d := by
    obtain ⟨p, y, hy, hy0, he⟩ := exists_mem_loop_edge_eq hL d
    exact ⟨p, vert_mem_plaquetteVertices_of_edge_eq hy hy0 he.symm, y, hy, hy0, he⟩
  -- a two-cell passes the vertex along two edges, and a second one along the third edge
  obtain ⟨d, rfl⟩ := Γ.vert_surjective v
  obtain ⟨p, hp, -⟩ := hcurve d
  obtain ⟨i, -, hi⟩ := (ofSystem S).mem_plaquetteVertices_iff_exists_entryPoint.1 hp
  have hx := (ofSystem S).entryPoint_mem_loop p i
  have hx0 := (ofSystem S).entryPoint_side p i
  generalize (ofSystem S).entryPoint p i = x at hi hx hx0
  obtain ⟨d', hd', h₁, h₂⟩ : ∃ d', Γ.vert d' = Γ.vert x.1 ∧ d' ≠ x.1 ∧ d' ≠ (S.exitPoint x).1 := by
    by_cases h : Γ.rot x.1 = (S.exitPoint x).1
    · exact ⟨Γ.rot (Γ.rot x.1), Γ.vert_rot_pow_apply x.1 2, S.trivalent.rot_rot_ne _,
        h ▸ S.trivalent.rot_rot_ne_rot _⟩
    · exact ⟨Γ.rot x.1, Γ.vert_rot_pow_apply x.1 1, S.trivalent.rot_ne _, h⟩
  obtain ⟨p', hp', y, hy, hy0, hye⟩ := hcurve d'
  have h := labelPart_one_ne_zero B b S hx hx0
    (by rw [plaquetteOp_labelPart B b fun z hz hz0 => hye ▸
      (S.edge_ne_of_dart_ne S.trivalent hx hz hx0 hz0 hd' h₁ h₂).symm, hw p hp])
    (labelPart_one_ne_zero B b S hy hy0 (hw p' (by rwa [← hi, ← hd'])) h0)
  obtain ⟨c, hc⟩ := not_forall.1 fun h' => h (PiLp.ext h')
  rw [labelPart_apply, labelPart_apply] at hc
  obtain ⟨he, hc⟩ := ite_ne_right_iff.1 hc
  obtain ⟨he', hc⟩ := ite_ne_right_iff.1 hc
  rw [hye] at he'
  have hadm : T.IsAdmissibleAt Γ b.1 c (Γ.vert x.1) := by
    have h := DFunLike.congr_fun
      ((ofSystem S).commute_vertexProj_plaquetteOp T B b (Γ.vert d) p).eq w
    rw [FurtherNotions.BoundaryStrings.plaquetteOp_mul_vertexProj hp, mul_apply_eq_comp, hw p hp] at h
    by_contra hn
    have h := congrArg (fun f => f c) h
    rw [← hi] at h
    simp [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, hn] at h
    exact hc h.symm
  intro h0
  have h := emptyPart_apply (T := T) (Γ := Γ) (Γ.vert d) w c
  rw [h0, if_pos fun z hz => dartLabel_eq_one_of_isAdmissibleAt T b S.trivalent hd' (Ne.symm h₁)
    hadm (dartLabel_dir_eq_one_iff.1 he) (dartLabel_dir_eq_one_iff.1 he') (hz.trans hi.symm)] at h
  exact hc h.symm

end FurtherTheorems.WalkerWang
