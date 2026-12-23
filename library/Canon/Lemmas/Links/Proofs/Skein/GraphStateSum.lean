import Canon.Lemmas.Skein.GraphEvaluation
import Canon.Published.Skein.GraphContraction

/-!
# State sums of graphs and contractions of tensors

A graph of `n`-valent sources and sinks is a network of alternating tensors with an `n × n` matrix
on every edge and every circle. If all matrices are the identity, the contraction of the network is
a state sum: a sum over the colourings of the edges with `n` colours. This identifies the state sums
`Skein.stateSum` and `Skein.RelGraphIn.stateMatrix` with values of the contractions
`Published.Skein.graphMatrix` and `Published.Skein.graphScalar`.

## Main results

* `Published.Links.GraphStateSum.stateSum_eq_graphMatrix`: the state sum of a relative graph.
* `Published.Links.GraphStateSum.stateSum_eq_graphScalar`: the state sum of a graph without
  univalent source and sink.
* `Published.Links.GraphStateSum.stateMatrix_mk`: the matrix of a relative graph in a cylinder.
* `Published.Links.GraphStateSum.exists_stateSum_ne_graphScalar`: a vertex of another valency.
-/

universe u v

namespace Published.Links.GraphStateSum

open Published.Skein _root_.Skein _root_.Skein.SikoraGraph

variable {n : ℕ} (R : Type v) [CommRing R] {D : SikoraGraph}

/-- A sum over the indices at the ends of the edges, with the identity matrix on every edge, is a
sum over the colourings of the edges. -/
theorem finsum_one_mul (w : (D.E × Bool → Fin n) → R) :
    ∑ᶠ f : D.E × Bool → Fin n,
        (∏ᶠ e, (1 : D.E → Matrix (Fin n) (Fin n) R) e (f (e, true)) (f (e, false))) * w f =
      ∑ᶠ c : D.E → Fin n, w fun h => c h.1 := by
  classical
  have := Fintype.ofFinite D.E
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
  refine (Fintype.sum_of_injective (fun (c : D.E → Fin n) h => c h.1)
    (fun c c' h => funext fun e => congrFun h (e, true)) _ _ (fun f hf => ?_) fun c => ?_).symm
  · obtain ⟨e, he⟩ : ∃ e, f (e, true) ≠ f (e, false) := by
      by_contra! H
      exact hf ⟨fun e => f (e, true), funext fun ⟨e, b⟩ => by cases b; exacts [H e, rfl]⟩
    have h0 : (1 : Matrix (Fin n) (Fin n) R) (f (e, true)) (f (e, false)) = 0 :=
      Matrix.one_apply_ne he
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ e) h0) _
  · simp

/-- The product of the traces of the identity matrices on the circles. -/
theorem finprod_trace_one : ∏ᶠ l, ((1 : D.L → Matrix (Fin n) (Fin n) R) l).trace =
    (n : R) ^ Nat.card D.L := by
  have := Fintype.ofFinite D.L
  simp [finprod_eq_prod_of_fintype]

/-- At an `n`-valent source or sink the weight of a colouring is the entry of the alternating
tensor. -/
theorem innerWeight_colourAt {v : D.V} (hv : D.IsSource n v ∨ D.IsSink n v) (c : D.E → Fin n) :
    innerWeight R (D.colourAt c v) = D.vertexTensor R n v fun h => c h.1 := by
  classical
  obtain ⟨b, hcard, hpure⟩ : ∃ b : Bool, Set.ncard {e | D.vertexOf (e, b) = v} = n ∧
      ∀ e, D.vertexOf (e, !b) ≠ v := hv.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
  obtain ⟨num, hnum, hsurj, hcol⟩ := exists_numbering (n := n) b hcard hpure
  have hdet : innerWeight R (D.colourAt c v) = ∑ σ : Equiv.Perm (Fin n),
      if ∀ k, c (num k) = σ k then ((Equiv.Perm.sign σ : ℤ) : R) else 0 := by
    have h (k j : Fin n) : (∃ s, ((k : ℕ) + 1, s, j) ∈ D.colourAt c v) ↔ c (num k) = j := by
      simp [hcol, Fin.val_inj]
    simp only [innerWeight, h]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, prod_boole, Units.smul_def, zsmul_eq_mul]
    simp [boole]
  have hb : (if ∃ e, D.vertexOf (e, b) = v then ∑ σ : Equiv.Perm (Fin n),
      if ∀ e, D.vertexOf (e, b) = v →
        ∃ k : Fin n, D.incidenceIndex (e, b) = k + 1 ∧ c e = σ k
      then ((Equiv.Perm.sign σ : ℤ) : R) else 0 else 1) = innerWeight R (D.colourAt c v) := by
    have h (σ : Equiv.Perm (Fin n)) : (∀ e, D.vertexOf (e, b) = v →
        ∃ k : Fin n, D.incidenceIndex (e, b) = k + 1 ∧ c e = σ k) ↔ ∀ k, c (num k) = σ k := by
      refine ⟨fun H k => ?_, fun H e he => ?_⟩
      · obtain ⟨k', hk, hc⟩ := H _ (hnum k).1
        obtain rfl : k = k' := Fin.ext (Nat.succ_injective ((hnum k).2.symm.trans hk))
        exact hc
      · obtain ⟨k, rfl⟩ := hsurj e he
        exact ⟨k, (hnum k).2, H k⟩
    simp only [h, hdet]
    rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨k⟩⟩
    · simp
    · exact if_pos ⟨_, (hnum k).1⟩
  rw [vertexTensor, Fintype.prod_eq_single b fun b' h => if_neg ?_]
  · exact hb.symm
  · rintro ⟨e, he⟩
    exact hpure e (Bool.eq_not.2 h ▸ he)

section Cylinder

variable {X : Type u} [TopologicalSpace X] {x₀ : X} (f : RelGraphRep X x₀ n)

/-- The state sum of the graph of a relative graph in a cylinder. -/
theorem stateSum_graph (a b : Fin n) :
    stateSum R f.graph a b = graphMatrix f.graph f.s f.t 1 1 b a := by
  classical
  rw [f.stateSum_eq R, graphMatrix, Matrix.of_apply, finprod_trace_one]
  simp only [← mul_ite_zero]
  rw [finsum_one_mul R fun g => if (∀ e, f.graph.src e = f.s → g (e, false) = a) ∧
    ∀ e, f.graph.tgt e = f.t → g (e, true) = b then
      ∏ᶠ v : {v : f.graph.V // v ≠ f.s ∧ v ≠ f.t}, f.graph.vertexTensor R n v g else 0]
  refine congrArg _ (finsum_congr fun c => ?_)
  have hs : (∀ e, f.graph.src e = f.s → c e = a) ↔ c f.firstEdge = a :=
    ⟨fun H => H _ f.src_firstEdge, fun H e he => RelGraphRep.eq_firstEdge he ▸ H⟩
  have ht : (∀ e, f.graph.tgt e = f.t → c e = b) ↔ c f.lastEdge = b :=
    ⟨fun H => H _ f.tgt_lastEdge, fun H e he => RelGraphRep.eq_lastEdge he ▸ H⟩
  have hI : f.innerProd R c = ∏ᶠ v : {v : f.graph.V // v ≠ f.s ∧ v ≠ f.t},
      f.graph.vertexTensor R n v fun h => c h.1 := by
    rw [RelGraphRep.innerProd, ← finprod_subtype_eq_finprod_offAt {f.s, f.t}]
    refine (finprod_congr fun v => ?_).trans
      (finprod_comp_equiv (Equiv.subtypeEquivRight fun v => by simp))
    have hv : v.1 ≠ f.s ∧ v.1 ≠ f.t := by simpa using v.2
    exact innerWeight_colourAt R (f.isGnPrime.other v hv.1 hv.2) c
  simp only [hs, ht, hI, boole]
  split_ifs <;> simp_all

/-- **The state matrix of a relative graph is a contraction**: the matrix
`Skein.RelGraphIn.stateMatrix` of the class of a relative graph is the transpose of its contraction
`Published.Skein.graphMatrix` with the identity matrix on every edge and on every circle. The
former has the colour at the source as its row, the latter the colour at the sink. -/
theorem stateMatrix_mk : RelGraphIn.stateMatrix R (Quot.mk _ f) =
    (graphMatrix f.graph f.s f.t 1 1).transpose :=
  Matrix.ext fun a b => stateSum_graph R f a b

end Cylinder

/-- **The state sum of a relative graph is a contraction**: for a graph `D` with the univalent
source `s` and the univalent sink `t` whose other vertices are `n`-valent sources and sinks, the
state sum `Skein.stateSum` with the colour `a` at `s` and the colour `b` at `t` is the entry in row
`b` and column `a` of the contraction `Published.Skein.graphMatrix` with the identity matrix on
every edge and on every circle. -/
theorem stateSum_eq_graphMatrix {s t : D.V} (h : D.IsGnPrime n s t) (a b : Fin n) :
    stateSum R D a b = graphMatrix D s t 1 1 b a :=
  stateSum_graph R (LabelledRelGraphRep.realize (X := Unit) (x₀ := ())
    ⟨D, s, t, h, ⟨fun _ => 1, fun _ => .mk 1⟩⟩) a b

/-- For a graph whose vertices are all `n`-valent sources and sinks, the state sum `Skein.stateSum`
does not depend on the two colours: it is the contraction `Published.Skein.graphScalar` with the
identity matrix on every edge and on every circle. -/
theorem stateSum_eq_graphScalar (h : D.IsGn n) (a b : Fin n) :
    stateSum R D a b = graphScalar D (1 : D.E → Matrix (Fin n) (Fin n) R) 1 := by
  rw [graphScalar, finprod_trace_one, finsum_one_mul R fun f => ∏ᶠ v, D.vertexTensor R n v f,
    stateSum]
  refine congrArg _ (finsum_congr fun c => finprod_congr fun v => ?_)
  rw [← innerWeight_colourAt R (h v)]
  by_cases hn : ∃ b' j, D.colourAt c v = {(1, b', j)}
  · obtain ⟨b', j, hj⟩ := hn
    obtain ⟨h1, -⟩ := ncard_eq_one_of_colourAt hj
    obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (h1 ▸ one_ne_zero)
    obtain rfl : n = 1 := by
      rcases h v with hv | hv <;> cases b'
      exacts [hv.1.symm.trans h1, absurd he (hv.2 e), absurd he (hv.2 e), hv.1.symm.trans h1]
    rw [hj]
    cases b'
    · simp [vertexWeight_source, innerWeight, boole, Fin.fin_one_eq_zero]
    · simp [vertexWeight_sink, innerWeight, boole, Fin.fin_one_eq_zero]
  · exact vertexWeight_inner R a b (fun ⟨j, hj⟩ => hn ⟨_, j, hj⟩) fun ⟨j, hj⟩ => hn ⟨_, j, hj⟩

/-- For the graph of one vertex without edges the state sum is `0` and the contraction is `1`. -/
theorem stateSum_of_isEmpty [Unique D.V] [IsEmpty D.E] [IsEmpty D.L] (a b : Fin (n + 1)) :
    stateSum R D a b = 0 ∧
      graphScalar D (1 : D.E → Matrix (Fin (n + 1)) (Fin (n + 1)) R) 1 = 1 := by
  have hc (c : D.E → Fin (n + 1)) (v : D.V) : D.colourAt c v = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨h, _, _⟩ => isEmptyElim h.1
  have hw : innerWeight R (∅ : Set (ℕ × Bool × Fin (n + 1))) = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by simp [boole]
  constructor
  · simp [stateSum, hc, vertexWeight, hw, (Set.singleton_ne_empty _).symm, finprod_unique]
  · simp [graphScalar, vertexTensor, finprod_of_isEmpty, finsum_unique]

/-- At vertices of other valencies the state sum `Skein.stateSum` and the contraction
`Published.Skein.graphScalar` can differ. -/
theorem exists_stateSum_ne_graphScalar [Nontrivial R] : ∃ D : SikoraGraph, ∀ a b : Fin (n + 1),
    stateSum R D a b ≠ graphScalar D (1 : D.E → Matrix (Fin (n + 1)) (Fin (n + 1)) R) 1 := by
  refine ⟨ofSubsingleton Unit Empty Empty Empty.elim Empty.elim fun _ h => h.1.elim, fun a b => ?_⟩
  have := @stateSum_of_isEmpty n R _
    (ofSubsingleton Unit Empty Empty Empty.elim Empty.elim fun _ h => h.1.elim)
    (inferInstanceAs (Unique Unit)) (inferInstanceAs (IsEmpty Empty))
    (inferInstanceAs (IsEmpty Empty)) a b
  rw [this.1, this.2]
  exact zero_ne_one

end Published.Links.GraphStateSum
