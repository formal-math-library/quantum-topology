/-
The coefficients with respect to the edge basis of a choice of paths.
-/
import Canon.Lemmas.Links.PlanarAlgebra.PathBasis
import Canon.Published.PlanarAlgebra.LoopCoefficients

/-!
# The coefficients with respect to the edge basis of a choice of paths

When the planar algebra of a finite bipartite graph is a subfactor planar algebra, the coefficients
with respect to the edge basis of a choice of paths are the values of the function on loops.
-/

noncomputable section

namespace Published.PlanarAlgebra

namespace LoopFunction

open ShadedPlanar BipartiteMultigraph PlanarEmbedding DartWalk
open scoped ComplexConjugate

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G : BipartiteMultigraph V} [DecidableEq G.Dart]
  {δ : ℝ} {lam : V → ℝ} (hpos : ∀ v, 0 < lam v)
  (heig : ∀ v, ∑ w, (G.adj v w : ℝ) * lam w = δ * lam v)
  {c : V} (hc : G.side c = false) (huniq : ∀ v, G.side v = false → v = c)
  {ξ : V → List G.Dart} (hξ : ∀ v, IsPath c (ξ v) v)

/-- The element of an edge path. -/
theorem pathBox_pathBasis {v w : V} (l : List G.Dart) (h : IsPath v l w) :
    (pathBasis hpos heig hc huniq hξ).pathBox l h =
      single c (ξ w ++ revWalk Dart.rev l ++ revWalk Dart.rev (ξ v))
        ((G.dartGraph hpos heig).wtProd (ξ w)) := by
  set B := pathBasis hpos heig hc huniq hξ with hB
  have hdep : ∀ v, B.depth v = (ξ v).length := fun _ => rfl
  induction l generalizing v with
  | nil =>
    obtain rfl : v = w := h
    refine (join_single hpos heig hc (hξ v) (hξ v) rfl ((hξ v).append (isPath_revWalk (hξ v)))
      rfl (two_mul _).symm (by simp [hdep]; omega) _ _ _ _ _).trans ?_
    rw [if_pos rfl, mul_mul_wtProd_revWalk hpos heig (hξ v) (hξ v)]
    simp
  | cons d l ih =>
    obtain ⟨rfl, h⟩ := h
    have hd : IsPath c (ξ d.src ++ [d]) d.dst := (hξ d.src).append ⟨rfl, rfl⟩
    have h₁ := B.exists_two_mul_eq h
    have h₂ := two_mul_mid B.bodd_depth d.index
    have e : B.pathBox (d :: l) ⟨rfl, h⟩ = join (P := fun c => G.Loop c → ℂ)
      (G.planarAlgebra lam hpos) (B.depth d.dst) (B.pathBox l h) (B.box d.src d.dst d.index)
      _ _ _ := rfl
    rw [e, ih h]
    refine (join_single hpos heig hc ((hξ w).append (isPath_revWalk h)) (hξ d.dst) rfl
      ((hξ d.dst).append (isPath_revWalk hd)) rfl ?_ ?_ _ _ _ _ _).trans ?_
    · rw [h₁]
      simp [hdep]
    · rw [h₂]
      simp [hdep]
      omega
    · rw [if_pos rfl, mul_mul_wtProd_revWalk hpos heig (hξ _) (hξ _)]
      simp [revWalk_append]

/-- The coefficients with respect to the edge basis of a choice of paths are the values. -/
theorem loopCoeff_pathBasis {δ' : ℝ} (h : IsSubfactor (G.planarAlgebra lam hpos) δ') {k : Colour}
    (x : G.Loop k → ℂ) : (pathBasis hpos heig hc huniq hξ).loopCoeff h k x = x := by
  set B := pathBasis hpos heig hc huniq hξ with hB
  set D := G.dartGraph hpos heig
  set K := D.starCalculus
  have hdep : ∀ v, B.depth v = (ξ v).length := fun _ => rfl
  refine funext fun γ => ?_
  show (G.planarAlgebra lam hpos).scalar false (B.loopDiagram x γ) / B.weight γ.1.1 = x γ
  have hw : (B.weight γ.1.1 : ℂ) = D.wtProd (ξ γ.1.1) * D.wtProd (ξ γ.1.1) := by
    rw [pathBasis_weight, wtProd_path hpos heig (hξ _), ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hpos _).le (hpos _).le)]
  have hne : D.wtProd (ξ γ.1.1) ≠ 0 :=
    left_ne_zero_of_mul_eq_one (wtProd_mul_wtProd_revWalk hpos heig (hξ γ.1.1))
  rw [hw, div_eq_iff (mul_ne_zero hne hne), scalar_eq_apply hpos hc huniq]
  refine (embLoop_apply hpos heig _ ⟨(c, []), hc, rfl, rfl⟩).symm.trans ?_
  rw [EdgeBasis.loopDiagram, embLoop_act hpos heig]
  have hγ := γ.2.2.2
  have hlen : γ.1.2.length = 2 * k.2 := γ.2.2.1
  set v := γ.1.1
  set l := γ.1.2
  set y := G.embLoop hpos heig (false, (B.depth v + l.length + B.depth v) / 2) (B.pathBox l hγ)
    with hy
  have hy' : y = D.wtProd (ξ v) • rowSingle G hpos heig c
      (ξ v ++ revWalk Dart.rev l ++ revWalk Dart.rev (ξ v)) false := by
    have hpath : IsPath c (ξ v ++ revWalk Dart.rev l ++ revWalk Dart.rev (ξ v)) c :=
      ((hξ v).append (isPath_revWalk hγ)).append (isPath_revWalk (hξ v))
    have hm := B.exists_two_mul_eq hγ
    rw [hy, pathBox_pathBasis]
    refine embLoop_single hpos heig hc hpath ?_ _
    show _ = 2 * ((B.depth v + l.length + B.depth v) / 2)
    rw [hm]
    simp [hdep]
    omega
  show K.eval _ (Slice.disc 0 false :: Slice.disc (B.depth v + 2 * k.2) true ::
    (maxes (B.depth v) (2 * k.2) ++ maxes 0 (B.depth v))) (K.unit false) c [] = _
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_cons, SliceCalculus.eval_append,
    SliceCalculus.eval_maxes, SliceCalculus.eval_maxes]
  show K.contract 0 (B.depth v) (K.contract (B.depth v) (2 * k.2) (K.ins (B.depth v + 2 * k.2)
    (G.embLoop hpos heig k x) (K.ins 0 y (K.unit false)))) c [] = _
  rw [K.ins_unit (embLoop_mem hpos heig _ (B.pathBox l hγ))]
  refine (DartGraph.contract_append (G := D) (b := B.depth v) _ c (a := []) [] rfl).trans ?_
  have hrr := revWalk_revWalk (rev := Dart.rev (G := G)) Dart.rev_rev
  have hend : ∀ u, endV Dart.dst c (ξ u) = u := fun u => (isPath_iff.1 (hξ u)).2
  have key : ∀ e ∈ walks D.src D.tgt c (B.depth v),
      ∀ f ∈ walks D.src D.tgt (endV D.tgt c e) (2 * k.2),
      K.ins (B.depth v + 2 * k.2) (G.embLoop hpos heig k x) y c
        (e ++ (f ++ (revWalk D.rev f ++ revWalk D.rev e))) =
      if e = ξ v ∧ f = revWalk Dart.rev l then D.wtProd (ξ v) * x γ else 0 := by
    intro e he f hf
    rw [mem_walks] at he hf
    have hins := DartGraph.ins_append (G := D) (embLoop_mem hpos heig k x) y c (a := e ++ f)
      (b := revWalk D.rev f) (revWalk D.rev e) (by rw [List.length_append, he.1, hf.1])
      (by rw [length_revWalk, hf.1])
    rw [List.append_assoc] at hins
    refine hins.trans ?_
    rw [hy']
    show _ * (D.wtProd (ξ v) * if c = c ∧ e ++ f ++ revWalk Dart.rev e =
      ξ v ++ revWalk Dart.rev l ++ revWalk Dart.rev (ξ v) then 1 else 0) = _
    have e₁ : e ++ f ++ revWalk Dart.rev e = ξ v ++ revWalk Dart.rev l ++ revWalk Dart.rev (ξ v) ↔
        e = ξ v ∧ f = revWalk Dart.rev l := by
      constructor
      · intro h
        rw [List.append_assoc, List.append_assoc] at h
        obtain ⟨h1, h2⟩ := List.append_inj h he.1
        exact ⟨h1, (List.append_inj h2 (by rw [hf.1, length_revWalk, hlen])).1⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    simp only [e₁, true_and]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [mul_one, mul_comm]
      congr 1
      have h1 : endV D.tgt c (ξ v ++ revWalk Dart.rev l) = v := by
        rw [endV_append]
        exact (congrArg (fun u => endV Dart.dst u (revWalk Dart.rev l)) (hend v)).trans
          (isPath_iff.1 (isPath_revWalk hγ)).2
      have h2 : revWalk D.rev (revWalk Dart.rev l) = l := hrr l
      rw [h1, h2]
      exact embLoop_apply hpos heig x γ
    · simp
  have hone : D.wtProd (revWalk Dart.rev l) = 1 := by
    rw [wtProd_path hpos heig (isPath_revWalk hγ), div_self (hpos v).ne', Real.sqrt_one,
      Complex.ofReal_one]
  have hl : revWalk Dart.rev l ∈ walks D.src D.tgt (endV D.tgt c (ξ v)) (2 * k.2) := by
    rw [mem_walks, length_revWalk, hlen, show endV D.tgt c (ξ v) = v from hend v]
    exact ⟨rfl, (isPath_iff.1 (isPath_revWalk hγ)).1⟩
  have key' : ∀ e ∈ walks D.src D.tgt c (B.depth v),
      D.wtProd e * K.contract (B.depth v) (2 * k.2) (K.ins (B.depth v + 2 * k.2)
        (G.embLoop hpos heig k x) y) c ([] ++ (e ++ (revWalk D.rev e ++ []))) =
      if e = ξ v then x γ * (D.wtProd (ξ v) * D.wtProd (ξ v)) else 0 := by
    intro e he
    rw [List.nil_append, List.append_nil]
    refine (congrArg (D.wtProd e * ·) ((DartGraph.contract_append (G := D) (b := 2 * k.2) _ c
      (a := e) _ (mem_walks.1 he).1).trans (Finset.sum_congr rfl fun f hf =>
        congrArg (D.wtProd f * ·) (key e he f hf)))).trans ?_
    by_cases h : e = ξ v
    · subst h
      simp only [true_and, if_true, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq', if_pos hl, hone]
      ring
    · simp [h]
  refine (Finset.sum_congr rfl key').trans ?_
  rw [Finset.sum_ite_eq', if_pos]
  exact mem_walks.2 ⟨rfl, (isPath_iff.1 (hξ v)).1⟩

end LoopFunction

end Published.PlanarAlgebra
