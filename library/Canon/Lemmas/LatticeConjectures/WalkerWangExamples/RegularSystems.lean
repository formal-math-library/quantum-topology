/-
Plaquette systems as plaquette curves.
-/
import Canon.LatticeConjectures.WalkerWang
import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.LatticeConjectures.PlaquetteCurves.OfSystem

/-!
# Regular systems as plaquette curves

A plaquette system is a family of plaquette curves each of which runs along an edge once. Along
such a curve the moving end of a string never turns and never meets the waiting junction, so the
operators of the general model are those of `FusionTheory.walkerWangPlaquette`.

* `LatticeConjectures.RegularModel.plaquetteOp_ofSystem`: the two plaquette operators agree.
-/

set_option synthInstance.maxSize 1024

namespace LatticeConjectures.RegularModel

open CombinatorialMapB FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : Γ.PlaquetteSystem P)

variable (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A chord of a curve that runs along an edge once is no turn. -/
theorem chordSteps_ofSystem {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) :
    (ofSystem L).chordSteps b x (L.chord x) =
      (FusionTheory.chordSteps Γ b L x (L.chord x)).map Sum.inl := by
  have hn : ¬ (legsPassed x (L.chord x) = 0 ∧ x.2.1 = false ∧ (L.chord x).2.1 = false) := by
    rintro ⟨h0, hxm, hym⟩
    obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 hx
    set y := L.next^[n] (L.start p) with hy
    have hd : (L.chord y).1 = y.1 := by
      by_contra hd
      unfold legsPassed at h0
      rw [if_neg (Ne.symm hd)] at h0
      split_ifs at h0
    have hm : (L.next y).2.1 = false ∧ (L.next y).1 = Γ.flip y.1 := by
      unfold PlaquetteSystem.next
      rw [← hd]
      rcases hz : L.chord y with ⟨d, c, top, i⟩
      rw [hz] at hym
      subst hym
      exact ⟨rfl, rfl⟩
    have h := L.once p n (n + 1) hxm (by
      rw [Function.iterate_succ_apply']
      exact hm.1) (by
      rw [Function.iterate_succ_apply']
      refine Eq.trans ?_ (congrArg Γ.edge hm.2).symm
      exact (Γ.edge_eq_iff _ _).2 (Or.inr rfl))
    rw [Function.iterate_succ_apply'] at h
    exact Γ.flip_ne _ (hm.2.symm.trans (congrArg Sigma.fst h).symm)
  refine (if_neg hn).trans ?_
  rw [FusionTheory.chordSteps, List.map_append, List.map_flatMap]
  congr 1
  · split_ifs <;> rfl
  · refine List.flatMap_congr fun j _ => ?_
    rw [List.map_cons]
    congr 1
    by_cases h₁ : j + 1 = legsPassed x (L.chord x) ∧ (L.chord x).2.1 = false
    · refine (if_pos h₁).trans ?_
      rw [if_pos h₁]
      split_ifs <;> rfl
    · refine (if_neg h₁).trans ?_
      rw [if_neg h₁]
      rfl

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The end never passes the waiting junction. -/
theorem loopSteps_ofSystem : (ofSystem L).loopSteps b p =
    ((L.loop p).flatMap fun x => FusionTheory.chordSteps Γ b L x (L.chord x)).map Sum.inl := by
  rw [PlaquetteCurves.loopSteps, List.map_flatMap]
  refine List.flatMap_congr fun x hx => ?_
  rw [if_neg, List.nil_append]
  · exact chordSteps_ofSystem L b p hx
  rintro ⟨hne, hm, he⟩
  obtain ⟨n, -, rfl⟩ := List.mem_iterate.1 hx
  exact hne (L.once p n 0 hm (L.start_mid p) he)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The steps of a regular curve leave the waiting junction as it is. -/
theorem prod_stepMatrix_inl (s : M) (l : List (D ⊕ (D × Bool × Bool))) (X' X) (j' j w' w) :
    (((l.map Sum.inl).map ((ofSystem L).stepMatrix T B b p s)).reverse).prod (X', (j', w'))
        (X, (j, w)) =
      if w' = w then ((l.map (T.stepMatrix B Γ b L p s)).reverse).prod (X', j') (X, j) else 0 := by
  induction l generalizing X j w X' j' w' with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : w' = w
    · simp only [h, and_true, if_true]
      exact if_congr ⟨fun h => Prod.ext h.1 h.2,
        fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩ rfl rfl
    · simp [h]
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep : ∀ Z k u, (ofSystem L).stepMatrix T B b p s (Sum.inl a) (Z, (k, u)) (X, (j, w)) =
        if u = w then T.stepMatrix B Γ b L p s a (Z, k) (X, j) else 0 := by
      intro Z k u
      obtain d | ⟨d, top, back⟩ := a <;>
        simp only [PlaquetteCurves.stepMatrix, FusionTheory.stepMatrix, Matrix.of_apply] <;>
        by_cases hu : u = w <;> simp [hu] <;> rfl
    refine (Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_eq_single w (fun u _ hu => ?_) (by simp)).trans ?_
    · exact (congrArg _ ((hstep Z k u).trans (if_neg hu))).trans (mul_zero _)
    by_cases hw : w' = w
    · refine Eq.trans ?_ (if_pos hw).symm
      exact Finset.sum_congr rfl fun Z _ => Finset.sum_congr rfl fun k _ =>
        congrArg₂ (· * ·) ((ih X' Z j' k w' w).trans (if_pos hw)) ((hstep Z k w).trans (if_pos rfl))
    · refine Eq.trans (Finset.sum_eq_zero fun Z _ => Finset.sum_eq_zero fun k _ => ?_)
        (if_neg hw).symm
      exact (congrArg (· * _) ((ih X' Z j' k w' w).trans (if_neg hw))).trans (zero_mul _)

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The pairs of equal junctions with a weight are the first junctions of a regular loop. -/
theorem sum_endWeight_diagonal (s old new : M) (out : Bool) (f : (Σ a b c, T.V a b c) → ℂ) :
    ∑ ψ, PlaquetteCurves.endWeight T s old new out ψ ψ * f ψ =
      ∑ ψ : T.V s (bif out then new else old) (bif out then old else new), f ⟨s, _, _, ψ⟩ := by
  have h : ∀ a b c (v : T.V a b c),
      PlaquetteCurves.endWeight T s old new out ⟨a, b, c, v⟩ ⟨a, b, c, v⟩ =
        if a = s ∧ b = (bif out then new else old) ∧ c = (bif out then old else new) then 1
          else 0 := by
    intro a b c v
    cases out
    · simp only [PlaquetteCurves.endWeight, Bool.false_eq_true, if_false, cond_false]
      exact if_congr (by tauto) rfl rfl
    · simp only [PlaquetteCurves.endWeight, if_true, cond_true]
      by_cases hh : a = s ∧ b = new ∧ c = old
      · obtain ⟨rfl, rfl, rfl⟩ := hh
        rw [if_pos ⟨rfl, rfl, rfl, rfl⟩, if_pos ⟨rfl, rfl, rfl⟩, mul_comm (T.qdim b),
          div_self (mul_ne_zero (T.qdim_pos _).ne' (T.qdim_pos _).ne')]
        exact Complex.ofReal_one
      · rw [if_neg hh, if_neg fun e => hh ⟨e.1, e.2.2.2, e.2.2.1⟩]
  simp only [Fintype.sum_sigma, h, ite_mul, one_mul, zero_mul, ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  exact (Fintype.sum_eq_single _ fun x hx => Finset.sum_eq_zero fun _ _ => if_neg hx).trans
    (Finset.sum_congr rfl fun _ _ => if_pos rfl)

/-- On a regular system the loop operators are those of the regular model. -/
theorem loopOp_ofSystem (s : M) :
    (ofSystem L).loopOp T B b p s = T.walkerWangLoopOp B Γ b L p s := by
  rw [PlaquetteCurves.loopOp, walkerWangLoopOp]
  refine congrArg _ (Matrix.ext fun c' c => ?_)
  simp only [Matrix.of_apply]
  refine if_congr Iff.rfl ?_ rfl
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ => ?_
  rw [PlaquetteCurves.transferMatrix, loopSteps_ofSystem, FusionTheory.transferMatrix]
  by_cases h : ∀ (w : plaquetteVertices Γ L p) (r : D), Γ.vert r = w → Γ.IsRoot b.1 r →
      T.IsStateAt Γ b.1 c' r (X' w) ∧ T.IsStateAt Γ b.1 c r (X w)
  · refine (if_pos h).trans ?_
    simp only [prod_stepMatrix_inl, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    exact (sum_endWeight_diagonal T s _ _ _ _).trans
      (Finset.sum_congr rfl fun ψ _ => (if_pos h).symm)
  · exact (if_neg h).trans (Finset.sum_eq_zero fun ψ _ => if_neg h).symm

/-- On a regular system the plaquette operators are those of the regular model. -/
theorem plaquetteOp_ofSystem :
    (ofSystem L).plaquetteOp T B b p = T.walkerWangPlaquette B Γ b L p := by
  simp only [PlaquetteCurves.plaquetteOp, walkerWangPlaquette, loopOp_ofSystem]

/-- On a regular system the ground spaces agree. -/
theorem groundSpace_ofSystem :
    (ofSystem L).groundSpace T B b = (⨅ v, LinearMap.ker ((T.vertexProj Γ b v).toLinearMap - 1)) ⊓
      ⨅ p, LinearMap.ker ((T.walkerWangPlaquette B Γ b L p).toLinearMap - 1) := by
  simp only [PlaquetteCurves.groundSpace, plaquetteOp_ofSystem]

end LatticeConjectures.RegularModel
