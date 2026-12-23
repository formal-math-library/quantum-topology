/-
The fourteen-dimensional module of U_q(g_2) inside the square of the seven-dimensional one.
-/
import Canon.Lemmas.FurtherNotions.G2Fundamental.Irreducible
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators
import Canon.Lemmas.Skein.Spider.G2.Realization

/-!
# The long fundamental module inside the square of the short one

* `FurtherNotions.G2Spider.doubleList`: the weight vectors as combinations of products of two labels.
* `FurtherNotions.G2Spider.exists_doubleIncl`: the inclusion of representations.
* `FurtherNotions.G2Spider.doubleCoord_injective`: it is injective.
-/

open CategoryTheory MonoidalCategory QuantumGroup PresentedBicategory

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature

/-- The weight vectors of the fourteen-dimensional module among products of two labels. -/
def doubleList : Fin 14 → List (B2.Mono × List Label) :=
  ![[(1, [1, 0]), (⟨-1, 1, 0⟩, [0, 1])],
    [(1, [2, 0]), (⟨-1, 1, 0⟩, [0, 2])],
    [(1, [3, 0]), (⟨1, -2, 0⟩, [2, 1]), (⟨-1, 1, 0⟩, [1, 2]), (⟨-1, 0, 0⟩, [0, 3])],
    [(1, [4, 0]), (⟨1, -1, 0⟩, [3, 1]), (⟨-1, 1, 0⟩, [1, 3]), (⟨-1, -1, 0⟩, [0, 4])],
    [(1, [5, 0]), (⟨1, -1, 0⟩, [3, 2]), (⟨-1, 1, 0⟩, [2, 3]), (⟨-1, -1, 0⟩, [0, 5])],
    [(1, [4, 1]), (⟨-1, 1, 0⟩, [1, 4])],
    [(1, [6, 0]), (⟨1, -1, 0⟩, [5, 1]), (⟨1, -1, 1⟩, [4, 2]), (⟨-1, 1, 0⟩, [3, 3]),
      (⟨1, -1, 0⟩, [3, 3]), (⟨-1, -1, 1⟩, [2, 4]), (⟨-1, -1, 0⟩, [1, 5]), (⟨-1, -2, 0⟩, [0, 6])],
    [(1, [5, 1]), (⟨1, -3, 0⟩, [4, 2]), (⟨-1, 1, 0⟩, [2, 4]), (⟨-1, -2, 0⟩, [1, 5])],
    [(1, [6, 1]), (⟨1, -1, 0⟩, [4, 3]), (⟨-1, 1, 0⟩, [3, 4]), (⟨-1, -1, 0⟩, [1, 6])],
    [(1, [5, 2]), (⟨-1, 1, 0⟩, [2, 5])],
    [(1, [6, 2]), (⟨1, -1, 0⟩, [5, 3]), (⟨-1, 1, 0⟩, [3, 5]), (⟨-1, -1, 0⟩, [2, 6])],
    [(1, [6, 3]), (⟨1, -2, 0⟩, [5, 4]), (⟨-1, 1, 0⟩, [4, 5]), (⟨-1, 0, 0⟩, [3, 6])],
    [(1, [6, 4]), (⟨-1, 1, 0⟩, [4, 6])],
    [(1, [6, 5]), (⟨-1, 1, 0⟩, [5, 6])]]

/-- The monomials of the quantum integer `[3]`. -/
abbrev three (t : Fin 14) : List (B2.Mono × Fin 14) :=
  [(⟨1, 2, 0⟩, t), (1, t), (⟨1, -2, 0⟩, t)]

/-- The action of a generator on a weight vector. -/
def doubleAct : Gen → Fin 14 → List (B2.Mono × Fin 14)
  | .raising i => ![![[], [], three 1, [(⟨1, 0, 1⟩, 2)], [], [(1, 3)], [(⟨1, 0, 1⟩, 4)], [(1, 4)],
        [(1, 6)], [], three 9, [(⟨1, 0, 1⟩, 10)], [(1, 11)], []],
      ![[], [(1, 0)], [], [], [(1, 3)], [], three 5, [(⟨1, 3, 0⟩, 5), (⟨1, -3, 0⟩, 5)], [],
        [(1, 7)], [(1, 8)], [], [], [(1, 12)]]] i
  | .lowering i => ![![[], [(1, 2)], [(⟨1, 0, 1⟩, 3)], three 5, [(1, 6)], [], [(⟨1, 0, 1⟩, 8)],
        [(1, 8)], [], [(1, 10)], [(⟨1, 0, 1⟩, 11)], three 12, [], []],
      ![[(1, 1)], [], [], [(1, 4)], [], [(1, 7)], three 9, [(⟨1, 3, 0⟩, 9), (⟨1, -3, 0⟩, 9)],
        [(1, 10)], [], [], [], [(1, 13)], []]] i
  | .torus i => fun t => [(⟨1, ![1, 3] i * G2Fundamental.weight t i, 0⟩, t)]

/-- The combination of weighted states given by weighted items. -/
def combine {ι : Type*} (f : ι → List (B2.Mono × List Label)) (l : List (B2.Mono × ι)) :
    List (B2.Mono × List Label) :=
  l.flatMap fun r => (f r.2).map fun o => (r.1 * o.1, o.2)

/-- The weight vectors are acted on alike in both places. -/
theorem doubleAct_doubleList : ∀ g ∈ Gen.all, ∀ t : Fin 14,
    vanishes (combine g.act (doubleList t) ++
      combine doubleList ((doubleAct g t).map fun r => (-r.1, r.2))) = true := by
  decide +kernel

noncomputable section

variable {K : Type} [Field K] (q : Kˣ)

/-- The matrix of a generator on the fourteen-dimensional module. -/
abbrev doubleMatrix : Gen → Matrix (Fin 14) (Fin 14) K
  | .raising i => G2Fundamental.e q i
  | .lowering i => G2Fundamental.f q i
  | .torus i => weightTorus CartanDatum.typeG2 q G2Fundamental.weight i

/-- The columns of the matrices are the lists. -/
theorem sum_doubleMatrix {W : Type*} [AddCommGroup W] [Module K W] (w : Fin 14 → W) (g : Gen)
    (t : Fin 14) : ∑ u, doubleMatrix q g u t • w u =
      ((doubleAct g t).map fun o => B2.Mono.eval q o.1 • w o.2).sum := by
  have h1 : qInt q 2 = B2.Mono.eval q ⟨1, 0, 1⟩ := by simp [B2.Mono.eval_mk]
  have h2 : qInt (q ^ 3) 2 = B2.Mono.eval q ⟨1, 3, 0⟩ + B2.Mono.eval q ⟨1, -3, 0⟩ := by
    simp [qInt_two_eq, B2.Mono.eval_mk]
  have h3 : qInt q 3 = B2.Mono.eval q ⟨1, 2, 0⟩ + (1 + B2.Mono.eval q ⟨1, -2, 0⟩) := by
    simp [G2Fundamental.qInt_three_eq, B2.Mono.eval_mk, add_assoc]
  rcases g with i | i | i
  · fin_cases i <;> fin_cases t <;>
      simp [doubleMatrix, doubleAct, G2Fundamental.e, Matrix.single_apply, add_smul, h1, h2, h3]
  · fin_cases i <;> fin_cases t <;>
      simp [doubleMatrix, doubleAct, G2Fundamental.f, Matrix.single_apply, add_smul, h1, h2, h3]
  · fin_cases i <;> simp [doubleMatrix, doubleAct, weightTorus, Matrix.diagonal_apply,
      CartanDatum.typeG2, B2.Mono.eval_mk, zpow_mul]

variable [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

include hq in
/-- The combination given by weighted items is the sum. -/
theorem vec_combine {ι : Type*} (f : ι → List (B2.Mono × List Label)) (l : List (B2.Mono × ι)) :
    B2.Mono.vec q (combine f l) =
      (l.map fun r => B2.Mono.eval (K := K) q r.1 • B2.Mono.vec q (f r.2)).sum := by
  induction l with
  | nil => simp [combine]
  | cons r l ih =>
    rw [combine, List.flatMap_cons, B2.Mono.vec_append, B2.Mono.vec_map_mul q (qInt_two_ne_zero q),
      List.map_cons, List.sum_cons, ← ih]
    rfl

/-- The coordinates of the fourteen-dimensional module among products of two labels. -/
def doubleCoord : (Fin 14 → K) →ₗ[K] (List Label →₀ K) :=
  Fintype.linearCombination K fun t => B2.Mono.vec q (doubleList t)

/-- A generator acts on the coordinates. -/
theorem doubleCoord_rho (g : Gen) (a : Fin 14 → K) :
    doubleCoord q ((G2Fundamental.V₂ q).ρ (g.elt q) a) = actOp q g (doubleCoord q a) := by
  have hρ : ∀ a : Fin 14 → K, (G2Fundamental.V₂ q).ρ (g.elt q) a = (doubleMatrix q g).mulVec a := by
    rcases g with i | i | i
    exacts [G2Fundamental.E_apply q i, G2Fundamental.F_apply q i, G2Fundamental.K_apply q i]
  suffices h : doubleCoord q ∘ₗ (G2Fundamental.V₂ q).ρ (g.elt q) = actOp q g ∘ₗ doubleCoord q from
    LinearMap.congr_fun h a
  refine (Pi.basisFun K (Fin 14)).ext fun t => ?_
  have h := B2.Mono.vec_eq_zero q (qInt_two_ne_zero q) (doubleAct_doubleList g (Gen.mem_all g) t)
  have hact : B2.Mono.vec q (combine g.act (doubleList t)) =
      actOp q g (B2.Mono.vec q (doubleList t)) := vec_flatMap q g.act (doubleList t)
  have hneg : B2.Mono.vec (K := K) q
      (combine doubleList ((doubleAct g t).map fun r => (-r.1, r.2))) =
        -((doubleAct g t).map fun o => B2.Mono.eval (K := K) q o.1 •
          B2.Mono.vec q (doubleList o.2)).sum := by
    rw [vec_combine]
    simp [List.sum_neg, Function.comp_def]
  rw [B2.Mono.vec_append, hneg, hact, ← sub_eq_add_neg, sub_eq_zero] at h
  have hb : Pi.basisFun K (Fin 14) t = Pi.single t 1 := Pi.basisFun_apply ..
  have hs : doubleCoord q (Pi.single t 1 : Fin 14 → K) = B2.Mono.vec q (doubleList t) :=
    (Fintype.linearCombination_apply_single ..).trans (one_smul _ _)
  refine (congrArg _ hb).trans (Eq.trans ?_ (((congrArg _ hb).trans (congrArg (actOp q g) hs)).trans
    (h.trans (sum_doubleMatrix q (fun u => B2.Mono.vec q (doubleList u)) g t).symm)).symm)
  refine (congrArg (doubleCoord q) ((hρ _).trans (Matrix.mulVec_single_one _ _))).trans ?_
  exact Fintype.linearCombination_apply ..

omit hq in
/-- A linear map that commutes with the generators is a homomorphism of representations. -/
theorem mem_intertwiners_of_gen
    {M N : Hopf.FDRep K (Uq K q (RootDatum.rootLattice CartanDatum.typeG2))} (f : M.V →ₗ[K] N.V)
    (h : ∀ (g : Gen) (a : M.V), f (M.ρ (g.elt q) a) = N.ρ (g.elt q) (f a)) :
    f ∈ Hopf.FDRep.intertwiners M N := by
  refine Hopf.FDRep.mem_intertwiners fun u => LinearMap.ext fun a => ?_
  change f (M.ρ u a) = N.ρ u (f a)
  have hK : ∀ i a, f (M.ρ (Uq.K K q _ (-Finsupp.single i 1)) a) =
      N.ρ (Uq.K K q _ (-Finsupp.single i 1)) (f a) := fun i a => by
    have h' := congrArg (N.ρ (Uq.K K q _ (-Finsupp.single i 1)))
      (h (.torus i) (M.ρ (Uq.K K q _ (-Finsupp.single i 1)) a))
    simp only [Gen.elt, ← Module.End.mul_apply, ← map_mul, Uq.K_mul_K, neg_add_cancel,
      add_neg_cancel, Uq.K_zero, map_one, Module.End.one_apply] at h'
    exact h'.symm
  have hu := (Uq.adjoin_rootLattice_generators (k := K) (q := q)
    (C := CartanDatum.typeG2)).symm ▸ Algebra.mem_top (x := u)
  induction hu using Algebra.adjoin_induction generalizing a with
  | mem u hu =>
    rcases hu with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    exacts [h (.raising i) a, h (.lowering i) a, h (.torus i) a, hK i a]
  | algebraMap r => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | mul u v _ _ hu hv => simp [hu, hv]

/-- The coordinates determine a vector. -/
theorem doubleCoord_injective : Function.Injective (doubleCoord q) := by
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have h := G2Fundamental.eq_top_of_stable q (LinearMap.ker (doubleCoord q)) hne
    (fun i v hv => ?_) fun i v hv => ?_
  · have h0 : doubleCoord q (Pi.single 0 1 : Fin 14 → K) = 0 :=
      LinearMap.mem_ker.1 (h.symm ▸ Submodule.mem_top)
    have hs : doubleCoord q (Pi.single 0 1 : Fin 14 → K) = B2.Mono.vec q (doubleList 0) :=
      (Fintype.linearCombination_apply_single ..).trans (one_smul _ _)
    have h1 := congrArg (fun w : List Label →₀ K => w [1, 0]) (hs.symm.trans h0)
    simp [vec_apply, doubleList] at h1
  · rw [← G2Fundamental.E_apply]
    exact LinearMap.mem_ker.2 ((doubleCoord_rho q (.raising i) v).trans
      ((congrArg _ (LinearMap.mem_ker.1 hv)).trans (map_zero _)))
  · rw [← G2Fundamental.F_apply]
    exact LinearMap.mem_ker.2 ((doubleCoord_rho q (.lowering i) v).trans
      ((congrArg _ (LinearMap.mem_ker.1 hv)).trans (map_zero _)))

omit hq in
/-- The coordinates are combinations of products of two labels. -/
theorem doubleCoord_mem (a : Fin 14 → K) :
    doubleCoord q a ∈ Finsupp.supported K K ((model q).states (strands 2)) := by
  rw [doubleCoord, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
  have h : ∀ t : Fin 14, ∀ r ∈ doubleList t, r.2.length = 2 := by decide
  replace h := h t
  generalize doubleList t = l at h
  induction l with
  | nil => simp
  | cons r l ih =>
    exact B2.Mono.vec_cons q r.1 r.2 l ▸ add_mem (Finsupp.single_mem_supported K _
      ((mem_states_iff q).2 (h r List.mem_cons_self)))
        (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

/-- The inclusion of the fourteen-dimensional module. -/
theorem exists_doubleIncl :
    ∃ ι : G2Fundamental.V₂ q ⟶ tensorWord (realization q).obj (strands 2),
      ∀ a, (realization q).wordCoord (strands 2) (ι.1 a) = doubleCoord q a := by
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective
    ((realization q).wordCoord (strands 2))
    (LinearMap.ker_eq_bot.2 ((realization q).wordCoord_injective _))
  have hf : ∀ a, (realization q).wordCoord (strands 2) (p (doubleCoord q a)) =
      doubleCoord q a := fun a => by
    obtain ⟨b, hb⟩ : doubleCoord q a ∈ LinearMap.range ((realization q).wordCoord (strands 2)) :=
      (realization q).range_wordCoord (strands 2) ▸ doubleCoord_mem q a
    rw [← hb]
    exact congrArg _ (LinearMap.congr_fun hp b)
  refine ⟨⟨p ∘ₗ doubleCoord q, mem_intertwiners_of_gen q _ fun g a =>
    (realization q).wordCoord_injective _ ?_⟩, hf⟩
  refine (hf _).trans ((doubleCoord_rho q g a).trans ?_)
  exact ((wordCoord_rho q (fun _ _ => trivial) g _ _).trans (congrArg (actOp q g) (hf a))).symm

end

end FurtherNotions.G2Spider
