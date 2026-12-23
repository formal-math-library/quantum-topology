import Canon.Bridge.Proofs.GilmerMasbaum.TreeForks
import Canon.Lemmas.Links2.Proofs.StrandShift.NestedCup
import Canon.Published2.TemperleyLieb.Reflection
import Canon.Published2.TemperleyLieb.TreeSkein

/-!
# Trees of forks in an algebra with a strand shift

The proofs join the leaves of a coloured tree by forks, or by merges, in an algebra with a strand
shift. The official diagrams have values in such an algebra. For every coloured tree that is
admissible at a level below which no quantum integer vanishes, the tree of forks is the value of the
official skein of the coloured tree, and the tree of merges is the value of its reflection.

## Main results

* `colourTree`, `exists_colourTree_eq`: the official coloured trees are the admissible coloured
  trees of the proofs.
* `evaluate_tensor`: the value of diagrams side by side.
* `evaluate_skein`: the trees of forks.
* `evaluate_reflect_skein`: the trees of merges.
-/

noncomputable section

namespace Published2.Links.StrandShift

open Canon Canon.PlanarMatching Published2.Links.TemperleyLieb
open Published2.TemperleyLieb (ColouredTree fork)

universe u v

variable {n m n' m' : ℕ}

section Tensor

variable {K : Type u} [CommRing K] {δ : K} {A : Type v} [Ring A] [Algebra K A]
  {S : Canon.StrandShift δ A}

/-- The numbers of points may be replaced by equal ones. -/
theorem IsValue.cast {D : PlanarMatching n m} {f : A} (h : IsValue S D f) (hn : n = n')
    (hm : m = m') : IsValue S (D.cast hn hm) f := by
  subst hn hm
  exact h

/-- Strands on the right of a diagram do not change the value. -/
theorem IsValue.tensor_id_right {D : PlanarMatching n m} {f : A} (h : IsValue S D f) :
    ∀ k, IsValue S (D.tensor (PlanarMatching.id k)) f
  | 0 => by rwa [PlanarMatching.tensor_id_zero]
  | k + 1 => by
    have e := PlanarMatching.tensor_assoc D (PlanarMatching.id k) (PlanarMatching.id 1)
    rw [PlanarMatching.tensor_id] at e
    have := (h.tensor_id_right k).tensor_id
    rw [← e] at this
    exact this

/-- Strands on the left of a diagram shift the value. -/
theorem IsValue.id_tensor_left : ∀ {n m : ℕ} {D : PlanarMatching n m} {f : A} (_ : IsValue S D f)
    (k : ℕ), IsValue S ((PlanarMatching.id k).tensor D) (S.sh k f)
  | _, _, _, _, h, 0 => by
    rw [PlanarMatching.id_zero_tensor]
    exact h.cast _ _
  | _, _, D, _, h, k + 1 => by
    have e := PlanarMatching.tensor_assoc (PlanarMatching.id k) (PlanarMatching.id 1) D
    rw [PlanarMatching.tensor_id] at e
    rw [← e]
    exact (h.id_tensor.id_tensor_left k).cast _ _

variable (S)

/-- Strands on the right do not change the value. -/
theorem evaluate_tensor_id_right (x : TemperleyLiebB.Diagram n m →₀ K) (k : ℕ) :
    evaluate S (n + k) (m + k)
        (TemperleyLiebB.tensorLin x (Finsupp.single (TemperleyLiebB.Diagram.id k) 1)) =
      evaluate S n m x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single a r =>
    obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
    obtain ⟨f, hf⟩ := exists_isValue S D
    rw [← Finsupp.smul_single_one, map_smul, map_smul, LinearMap.smul_apply, map_smul,
      TemperleyLiebB.tensorLin_single_single, ← matchingEquiv_id, ← matchingEquiv_tensor, mul_one,
      evaluate_single hf, evaluate_single (hf.tensor_id_right k)]

/-- Strands on the left shift the value. -/
theorem evaluate_id_tensor_left (x : TemperleyLiebB.Diagram n m →₀ K) (k : ℕ) :
    evaluate S (k + n) (k + m)
        (TemperleyLiebB.tensorLin (Finsupp.single (TemperleyLiebB.Diagram.id k) 1) x) =
      S.sh k (evaluate S n m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single a r =>
    obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
    obtain ⟨f, hf⟩ := exists_isValue S D
    rw [← Finsupp.smul_single_one (matchingEquiv n m D), map_smul, map_smul, map_smul, map_smul,
      TemperleyLiebB.tensorLin_single_single, ← matchingEquiv_id, ← matchingEquiv_tensor, mul_one,
      evaluate_single hf, evaluate_single (hf.id_tensor_left k)]

/-- The value of two combinations of diagrams side by side. -/
theorem evaluate_tensor (x : TemperleyLiebB.Diagram n m →₀ K)
    (y : TemperleyLiebB.Diagram n' m' →₀ K) :
    evaluate S (n + n') (m + m') (TemperleyLiebB.tensorLin x y) =
      evaluate S n m x * S.sh n (evaluate S n' m' y) := by
  have h := TemperleyLiebB.compose_tensorLin δ
    (Finsupp.single (TemperleyLiebB.Diagram.id n) 1) x y
    (Finsupp.single (TemperleyLiebB.Diagram.id m') 1)
  rw [TemperleyLiebB.compose_id_left, TemperleyLiebB.compose_id_right] at h
  rw [← h, evaluate_compose, evaluate_tensor_id_right, evaluate_id_tensor_left]

/-- The value of the reflected diagrams is the value in the opposite algebra. -/
theorem evaluate_reflect (x : TemperleyLiebB.Diagram n m →₀ K) :
    evaluate S m n (Published2.TemperleyLieb.reflect δ n m x) = (evaluate S.op n m x).unop := by
  induction x using Finsupp.induction_linear with
  | zero => exact (map_zero ((evaluate S m n).comp TemperleyLiebB.flipLin)).trans (by simp)
  | add x y hx hy =>
    exact (map_add ((evaluate S m n).comp TemperleyLiebB.flipLin) x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (by simp))
  | single a r =>
    obtain ⟨D, rfl⟩ := (matchingEquiv n m).surjective a
    obtain ⟨f, hf⟩ := exists_isValue S.op D
    have e : Published2.TemperleyLieb.reflect δ n m (Finsupp.single (matchingEquiv n m D) r) =
      Finsupp.single (matchingEquiv m n D.reflect) r := Finsupp.mapDomain_single
    refine (congrArg (evaluate S m n) e).trans ?_
    rw [← Finsupp.smul_single_one, map_smul, ← Finsupp.smul_single_one (matchingEquiv n m D),
      map_smul, evaluate_single hf, evaluate_single hf.unop, MulOpposite.unop_smul]

/-- The value of the official trivalent vertex is a shifted product of nested cups. -/
theorem evaluate_fork {a b c : ℕ} (ha : a ≤ b + c) (hb : b ≤ a + c) (hc : c ≤ a + b)
    (he : Even (a + b + c)) :
    evaluate S c (a + b) (Finsupp.single (fork ha hb hc he) 1) =
      S.sh ((a + c - b) / 2) (S.arcCup ((a + b - c) / 2)) := by
  have hcast : ∀ {n m n' m' : ℕ} (hn : n = n') (hm : m = m') (D : TemperleyLiebB.Diagram n m),
      evaluate S n' m' (Finsupp.single
        (_root_.cast (congrArg₂ TemperleyLiebB.Diagram hn hm) D) 1) =
          evaluate S n m (Finsupp.single D 1) := by
    rintro n m _ _ rfl rfl D
    rfl
  have h := evaluate_tensor_id_right S (TemperleyLiebB.tensorLin
    (Finsupp.single (TemperleyLiebB.Diagram.id ((a + c - b) / 2)) 1)
    (Finsupp.single (TemperleyLiebB.Diagram.rainbowCup ((a + b - c) / 2)) 1)) ((b + c - a) / 2)
  rw [evaluate_id_tensor_left, TemperleyLiebB.tensorLin_single_single,
    TemperleyLiebB.tensorLin_single_single, mul_one, mul_one] at h
  obtain ⟨d, hd⟩ := he
  exact (hcast (by omega) (by omega) _).trans (h.trans (congrArg _ (evaluate_nestedCup S _)))

end Tensor

/-- The coloured tree of the proofs with the same shape and the same colours as an official one. -/
def colourTree : {c n : ℕ} → ColouredTree c n → ColourTree
  | _, _, .edge c => .leaf c
  | c, _, .vertex _ _ _ _ l r => .node c (colourTree l) (colourTree r)

/-- The colour of the root edge. -/
theorem root_colourTree : ∀ {c n : ℕ} (t : ColouredTree c n), (colourTree t).root = c
  | _, _, .edge _ => rfl
  | _, _, .vertex .. => rfl

/-- Every coloured tree of the proofs that is admissible at some level is an official one. -/
theorem exists_colourTree_eq {k : ℕ} : ∀ {T : ColourTree}, T.IsAdmissible k →
    ∃ (n : ℕ) (t : ColouredTree T.root n), colourTree t = T
  | .leaf c, _ => ⟨c, .edge c, rfl⟩
  | .node c L R, ⟨hv, hL, hR⟩ => by
    obtain ⟨m, l, hl⟩ := exists_colourTree_eq hL
    obtain ⟨n, r, hr⟩ := exists_colourTree_eq hR
    rw [TL.truncatedCG] at hv
    split_ifs at hv with h
    exact ⟨m + n, .vertex h.1 h.2.1 h.2.2.1 (Nat.even_iff.2 h.2.2.2.2) l r,
      congrArg₂ (ColourTree.node c) hl hr⟩

variable {K : Type u} [Field K] {δ : K} {A : Type v} [Ring A] [Algebra K A]
  (S : Canon.StrandShift δ A) {q : Kˣ}

/-- The trees of merges are the trees of forks of the opposite algebra. -/
theorem op_treeFork : ∀ T : ColourTree, S.op.treeFork q T = .op (S.treeMerge q T)
  | .leaf s => S.op_projection q s
  | .node c l r => by
    rw [StrandShift.treeFork, StrandShift.treeMerge, op_treeFork l, op_treeFork r, S.op_sh,
      StrandShift.forkOf, S.op_fork, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
    rfl

variable (hδ : δ = -qInt q 2) {k : ℕ} (hq : ∀ d : ℕ, 0 < d → d ≤ k → qInt q d ≠ 0)
include hδ hq

/-- A tree of forks absorbs the projection at its root. -/
theorem treeFork_mul_projection : ∀ {T : ColourTree}, T.IsAdmissible k →
    S.treeFork q T * S.projection q T.root = S.treeFork q T
  | .leaf c, h => S.projection_mul_self hδ (fun d h0 hd => hq d h0 (Nat.lt_succ_iff.1 hd))
      (Nat.lt_succ_iff.2 h)
  | .node c l r, h => by
    obtain ⟨x, y, z, ha, hb, hc, -⟩ := TL.exists_vertex h.1
    have hP := S.projection_mul_self hδ (fun d h0 hd => hq d h0 (Nat.lt_succ_iff.1 hd))
      (Nat.lt_succ_iff.2 h.root_le)
    rw [StrandShift.treeFork, S.forkOf_eq q ha hb hc, S.fork_eq q ha hb hc]
    exact (mul_assoc _ _ _).trans (congrArg _ ((mul_assoc _ _ _).trans (congrArg _ hP)))

/-- **The trees of forks are the official skeins of coloured trees**, for every coloured tree that
is admissible at level `k`, if the quantum integers up to `k` do not vanish. -/
theorem evaluate_skein : ∀ {c n : ℕ} (t : ColouredTree c n), (colourTree t).IsAdmissible k →
    evaluate S c n (t.skein K δ) = S.treeFork q (colourTree t)
  | _, _, .edge c, _ => (tlHom_eq_evaluate S (TemperleyLiebB.jonesWenzl K δ c)).symm.trans
      (tlHom_jonesWenzl S q hδ c)
  | c, _, .vertex (a := a) (b := b) (m := m) (n := n) ha hb hc he l r, h => by
    obtain ⟨-, hl, hr⟩ := h
    let x : TemperleyLiebB.Diagram a m →₀ K := l.skein K δ
    let y : TemperleyLiebB.Diagram b n →₀ K := r.skein K δ
    have hx : evaluate S a m x = S.treeFork q (colourTree l) := evaluate_skein l hl
    have hy : evaluate S b n y = S.treeFork q (colourTree r) := evaluate_skein r hr
    have hc' : evaluate S c c (TemperleyLiebB.jonesWenzl K δ c) = S.projection q c :=
      (tlHom_eq_evaluate S _).symm.trans (tlHom_jonesWenzl S q hδ c)
    have e := evaluate_compose (S := S) (n := c) (m := c) (k := m + n)
      (TemperleyLiebB.jonesWenzl K δ c) (TemperleyLiebB.compose δ
        (Finsupp.single (fork ha hb hc he) 1) (TemperleyLiebB.tensorLin x y))
    rw [evaluate_compose, evaluate_tensor, evaluate_fork, hx, hy, hc'] at e
    refine e.trans ?_
    have hL := treeFork_mul_projection S hδ hq hl
    have hR := treeFork_mul_projection S hδ hq hr
    rw [root_colourTree] at hL hR
    show _ = S.treeFork q (colourTree l) * S.sh (colourTree l).root (S.treeFork q (colourTree r)) *
      S.forkOf q (colourTree l).root (colourTree r).root c
    obtain ⟨d, hd⟩ := he
    rw [root_colourTree, root_colourTree, StrandShift.forkOf,
      S.fork_eq q (a := a) (b := b) (c := c) (by omega) (by omega) (by omega)]
    have key : S.treeFork q (colourTree l) * S.sh a (S.treeFork q (colourTree r)) *
        (S.projection q a * S.sh a (S.projection q b)) =
          S.treeFork q (colourTree l) * S.sh a (S.treeFork q (colourTree r)) := by
      rw [mul_assoc, ← mul_assoc (S.sh a _), ← S.projection_comm q _ le_rfl, mul_assoc, ← map_mul,
        hR, ← mul_assoc, hL]
    rw [mul_assoc _ (S.sh _ (S.arcCup _)), mul_assoc (S.projection q a * _), ← mul_assoc _ (_ * _),
      key]

/-- **The trees of merges are the official skeins of coloured trees, reflected**, for every coloured
tree that is admissible at level `k`, if the quantum integers up to `k` do not vanish. -/
theorem evaluate_reflect_skein {c n : ℕ} (t : ColouredTree c n)
    (ht : (colourTree t).IsAdmissible k) :
    evaluate S n c (Published2.TemperleyLieb.reflect δ c n (t.skein K δ)) =
      S.treeMerge q (colourTree t) :=
  (evaluate_reflect S (t.skein K δ)).trans (congrArg MulOpposite.unop
    ((evaluate_skein S.op hδ hq t ht).trans (op_treeFork S _)))

end Published2.Links.StrandShift
