/-
The diagrams with a cap as families of vectors.
-/
import Canon.Lemmas.FurtherTheory.Webster.StendhalInsert
import Canon.Lemmas.FurtherNotions.WebsterBox.BoxIdeal
import Canon.Lemmas.FurtherNotions.WebsterBox.CapAction
import Canon.Lemmas.FurtherNotions.WebsterBox.CutPaths
import Canon.Lemmas.FurtherNotions.WebsterBox.Family

/-!
# The diagrams with a cap as families of vectors

## Main definitions

* `FurtherNotions.Webster.capVector`: the cap with its maximum at a place.

## Main results

* `FurtherNotions.Webster.capAct_capTensor`: diagrams above and below a cap.
-/

namespace FurtherNotions.Webster

open FoamCat.Webster KLR FurtherTheory.Webster FloerLinks.Webster.InsertDescent
open KLRAlgebra (Seq psi)

variable {I k N : Type*} [Field k] [AddCommGroup N] [Module k N] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}

attribute [local instance] cutsFintype

section Vector

variable (k) in
/-- A vector at one pair of cuts. -/
noncomputable def cutVector (κ : Cuts l ν) (κ' : Cuts (l + 2) (ν + g)) :
    N →ₗ[k] Cuts l ν → Cuts (l + 2) (ν + g) → N :=
  LinearMap.single k (fun _ => Cuts (l + 2) (ν + g) → N) κ ∘ₗ LinearMap.single k (fun _ => N) κ'

/-- Its entries. -/
theorem cutVector_apply (κ κ₁ : Cuts l ν) (κ' κ₂ : Cuts (l + 2) (ν + g)) (n : N) :
    cutVector k κ κ' n κ₁ κ₂ = if κ₁ = κ ∧ κ₂ = κ' then n else 0 := by
  show (Pi.single κ (Pi.single κ' n) : Cuts l ν → Cuts (l + 2) (ν + g) → N) κ₁ κ₂ = _
  rcases eq_or_ne κ₁ κ with rfl | h
  · rw [Pi.single_eq_same]
    rcases eq_or_ne κ₂ κ' with rfl | h
    · rw [Pi.single_eq_same, if_pos ⟨rfl, rfl⟩]
    · rw [Pi.single_eq_of_ne h, if_neg fun e => h e.2]
  · rw [Pi.single_eq_of_ne h, if_neg fun e => h e.1]
    rfl

/-- A diagram above it with one entry. -/
theorem aboveAct_single (σ : KLRAlgebra Q ν →ₐ[k] Module.End k N)
    {a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν} {κ₀ κ₁ : Cuts l ν} {c : KLRAlgebra Q ν}
    (ha : cutRep C Q (lamPlus ∘ gapSkip j) (fun _ => False) a = Matrix.single κ₁ κ₀ c)
    (κ : Cuts l ν) (κ' : Cuts (l + 2) (ν + g)) (n : N) :
    aboveAct C lamPlus j σ a (cutVector k κ κ' n) =
      if κ₀ = κ then cutVector k κ₁ κ' (σ c n) else 0 := by
  refine funext fun κ₂ => funext fun κ₃ => ?_
  rw [aboveAct_apply, ha, Finset.sum_eq_single κ (fun κ₀ _ h => ?_) fun h =>
    absurd (Finset.mem_univ _) h]
  · rw [cutVector_apply]
    rcases eq_or_ne κ₀ κ with rfl | h
    · rw [if_pos rfl, cutVector_apply]
      rcases eq_or_ne κ₂ κ₁ with rfl | h
      · rw [Matrix.single_apply_same]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨rfl, h1.2⟩ h2
        · exact absurd ⟨rfl, h2.2⟩ h1
        · exact map_zero _
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ fun e => h e.1.symm, map_zero,
          LinearMap.zero_apply, if_neg fun e => h e.1]
    · rw [if_neg h, Matrix.single_apply_of_ne _ _ _ _ _ fun e => h e.2, map_zero]
      rfl
  · rw [cutVector_apply, if_neg fun h' => h h'.1, map_zero]

/-- A diagram below it. -/
theorem belowAct_flip_cutVector (ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N)
    (b : StendhalAlgebra Q lamPlus (ν + g)) (κ : Cuts l ν) (κ' : Cuts (l + 2) (ν + g)) (n : N) :
    belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus b) (cutVector k κ κ' n) =
      ∑ κ₁, cutVector k κ κ₁ (ρ (psi Q _ (cutRep C Q lamPlus (· = j.succ) b κ' κ₁)) n) := by
  refine funext fun κ₂ => funext fun κ₃ => ?_
  rw [belowAct_flip_apply, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single κ'
    (fun κ₀ _ h => ?_) fun h => absurd (Finset.mem_univ _) h, Finset.sum_eq_single κ₃
    (fun κ₀ _ h => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [cutVector_apply, cutVector_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ⟨h1.1, rfl⟩ h2
    · exact absurd ⟨h2.1, rfl⟩ h1
    · exact map_zero _
  · rw [cutVector_apply, if_neg fun h' => h h'.2.symm]
  · rw [cutVector_apply, if_neg fun h' => h h'.2, map_zero]

/-- A diagram below it with one entry. -/
theorem belowAct_flip_single (ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N)
    {b : StendhalAlgebra Q lamPlus (ν + g)} {κ₀ κ₁ : Cuts (l + 2) (ν + g)}
    {c : KLRAlgebra Q (ν + g)} (hb : cutRep C Q lamPlus (· = j.succ) b = Matrix.single κ₀ κ₁ c)
    (κ : Cuts l ν) (κ' : Cuts (l + 2) (ν + g)) (n : N) :
    belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus b) (cutVector k κ κ' n) =
      if κ₀ = κ' then cutVector k κ κ₁ (ρ (psi Q _ c) n) else 0 := by
  rw [belowAct_flip_cutVector, hb]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single κ₁ (fun κ₂ _ h => ?_) fun h => absurd (Finset.mem_univ _) h,
      Matrix.single_apply_same]
    rw [Matrix.single_apply_of_ne _ _ _ _ _ fun e => h e.2.symm, map_zero, map_zero,
      LinearMap.zero_apply, map_zero]
  · refine Finset.sum_eq_zero fun κ₂ _ => ?_
    rw [Matrix.single_apply_of_ne _ _ _ _ _ fun e => h e.1, map_zero, map_zero,
      LinearMap.zero_apply, map_zero]

end Vector

section Cap

variable (g) in
/-- The cuts by the red strands below a cap. -/
noncomputable def belowCut (x : CapPlace lamPlus j ν) : Cuts (l + 2) (ν + g) :=
  (insertTriple x (between lamPlus j (KLRAlgebra.Seq.nonempty g).some)).kappa

/-- The left red end of the cap. -/
theorem belowCut_castSucc (x : CapPlace lamPlus j ν) : (belowCut g x j.castSucc : ℕ) = x.pos :=
  kappa_redEnd x _ 0

/-- The right red end of the cap. -/
theorem belowCut_succ (x : CapPlace lamPlus j ν) :
    (belowCut g x j.succ : ℕ) = x.pos + Multiset.card g :=
  kappa_redEnd x _ 1

/-- The matrix of the arrangements below a cap. -/
theorem cutRep_capIdem (m₀ : Fin (l + 2) → Prop) [DecidablePred m₀] (w : List I)
    (x : CapPlace lamPlus j ν) : cutRep C Q lamPlus m₀ (Stendhal.capIdem C Q w x) =
      Matrix.single (belowCut _ x) (belowCut _ x)
        (∑ s, KLRAlgebra.idem Q (insertSeq x.triple.seq x.pos s)) := by
  classical
  let e : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)} ≃
        Seq (capContent C w lamPlus j) :=
    ⟨fun s => s.1.seq, fun s => ⟨between lamPlus j s, rfl, rfl⟩,
      fun s => Subtype.ext (eq_between s.2.1 s.2.2).symm, fun s => rfl⟩
  rw [Stendhal.capIdem, finsum_eq_sum_of_fintype, map_sum]
  refine (Fintype.sum_equiv e _ (fun s => Matrix.single (belowCut _ x) (belowCut _ x)
    (KLRAlgebra.idem Q (insertSeq x.triple.seq x.pos s))) fun s => ?_).trans
      (map_sum (Matrix.singleAddMonoidHom (α := KLRAlgebra Q _) _ _) _ _).symm
  rw [cutRep_idem]
  have h := eq_between s.2.1 s.2.2
  exact (congrArg (fun t => Matrix.single (insertTriple x t).kappa (insertTriple x t).kappa
    (KLRAlgebra.idem Q (insertTriple x t).seq)) h).trans rfl

/-- The diagrams of a box with all labels. -/
theorem IsBoxMap.sum_idem {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N} {i : Seq ν} {q : ℕ}
    {φ : KLRAlgebra Q g →ₗ[k] N} (hφ : IsBoxMap ρ i q φ) (d : KLRAlgebra Q g) :
    ρ (∑ s, KLRAlgebra.idem Q (insertSeq i q s)) (φ d) = φ d := by
  rw [map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun s _ => hφ.idem s d, ← map_sum,
    ← Finset.sum_mul, KLRAlgebra.sum_idem, one_mul]

/-- A diagram below a cap that ends in another one. -/
theorem belowAct_flip_mul_capIdem {w : List I}
    (ρ : KLRAlgebra Q (ν + capContent C w lamPlus j) →ₐ[k] Module.End k N)
    (z : StendhalAlgebra Q lamPlus (ν + capContent C w lamPlus j)) (y : CapPlace lamPlus j ν)
    (κ : Cuts l ν) (κ' : Cuts (l + 2) (ν + capContent C w lamPlus j)) (n : N) :
    belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus (z * Stendhal.capIdem C Q w y))
        (cutVector k κ κ' n) = cutVector k κ (belowCut _ y)
      (ρ (∑ s, KLRAlgebra.idem Q (insertSeq y.triple.seq y.pos s))
        (ρ (psi Q _ (cutRep C Q lamPlus (· = j.succ) z κ' (belowCut _ y))) n)) := by
  rw [belowAct_flip_cutVector, map_mul, cutRep_capIdem, Finset.sum_eq_single (belowCut _ y)
    (fun κ₀ _ h => ?_) fun h => absurd (Finset.mem_univ _) h]
  · rw [Matrix.mul_single_apply_same, KLRAlgebra.psi_mul, map_sum (psi Q _)]
    simp only [KLRAlgebra.psi_idem]
    rw [map_mul, Module.End.mul_apply]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, map_zero, map_zero, LinearMap.zero_apply,
      map_zero]

/-- The arrangements below a cap with all its strands between the red ends. -/
theorem kappa_insertTriple_eq_iff {x : CapPlace lamPlus j ν}
    {s : StendhalTriple (capPair lamPlus j) g} :
    (insertTriple x s).kappa = belowCut g x ↔ s = between lamPlus j s.seq := by
  refine ⟨fun h => ?_, fun h => (congrArg (fun t => (insertTriple x t).kappa) h).trans rfl⟩
  have key : ∀ m, s.kappa m = (between lamPlus j s.seq).kappa m := fun m => Fin.ext <| by
    have h1 := congrArg (fun κ : Cuts (l + 2) (ν + g) => (κ (redEnd j m) : ℕ)) h
    simp only [kappa_redEnd, belowCut] at h1
    exact Nat.add_left_cancel h1
  exact eq_between (congrArg Fin.val (key 0)) (congrArg Fin.val (key 1))

section Placed

variable {ρ : KLRAlgebra Q (ν + g) →ₐ[k] Module.End k N} {x : CapPlace lamPlus j ν}
  {φ : KLRAlgebra Q g →ₗ[k] N} {J : Set (KLRAlgebra Q g)}

omit hQ in
/-- Dots on a strand of the box, below given labels. -/
theorem IsBoxMap.psi_dotAt_pow_mul_idem {i : Seq ν} {q : ℕ} (hφ : IsBoxMap ρ i q φ) (s : Seq g)
    {c : ℕ} (hc : c < Multiset.card g) (n : ℕ) (d : KLRAlgebra Q g) :
    ρ (psi Q _ (KLRAlgebra.dotAt Q (ν + g) (q + c) ^ n * KLRAlgebra.idem Q (insertSeq i q s)))
      (φ d) = φ (KLRAlgebra.dotAt Q g c ^ n * (KLRAlgebra.idem Q s * d)) := by
  rw [((show Commute _ _ from dotAt_mul_idem_comm _ _).pow_left n).eq, KLRAlgebra.psi_mul,
    KLRAlgebra.psi_idem, psi_dotAt_pow, map_mul, Module.End.mul_apply, hφ.idem, hφ.dot_pow hc]

variable (hφ : IsBoxMap ρ x.triple.seq x.pos φ)
  (hJ : IsBoxIdeal J (lamPlus j.castSucc) (lamPlus j.succ)) (hφJ : ∀ d ∈ J, φ d = 0) (κ : Cuts l ν)
include hφ hJ hφJ

/-- A strand that leaves the box on the right. -/
theorem belowAct_flip_up {m : Fin 2} {s t : StendhalTriple (capPair lamPlus j) g} (h : s.Step m t)
    (d : KLRAlgebra Q g) : belowAct C lamPlus j ρ
      (StendhalAlgebra.flip Q lamPlus (StendhalAlgebra.up Q lamPlus (step x h)))
      (cutVector k κ (belowCut g x) (φ d)) = 0 := by
  rw [belowAct_flip_single ρ (cutRep_up C Q lamPlus _ _)]
  by_cases h1 : (insertTriple x t).kappa = belowCut g x
  · rw [if_pos h1]
    have h2 := h.kappa_eq
    have h3 := kappa_insertTriple_eq_iff.1 h1
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have h4 : (t.kappa 0 : ℕ) = 0 := by rw [h3]; rfl
      omega
    · have h4 : (t.kappa 1 : ℕ) = Multiset.card g := by rw [h3]; rfl
      have h5 : (s.kappa 1 : ℕ) < Multiset.card g := by omega
      have h6 : (if redEnd j 1 = j.succ then lamPlus (redEnd j 1)
          ((insertTriple x s).seq (step x h).strand) else 0) =
            lamPlus j.succ (s.seq ⟨s.kappa 1, h5⟩) :=
        (if_pos rfl).trans (congrArg (lamPlus j.succ)
          ((congrArg _ (strand x h)).trans (seq_place x s _)))
      rw [h6, kappa_redEnd]
      refine (congrArg _ ((hφ.psi_dotAt_pow_mul_idem s.seq h5 _ d).trans
        (hφJ _ (hJ.last _ _ _ (by omega) (label_of_lt _ h5) _)))).trans (map_zero _)
  · rw [if_neg h1]

/-- A strand that leaves the box on the left. -/
theorem belowAct_flip_down {m : Fin 2} {s t : StendhalTriple (capPair lamPlus j) g}
    (h : s.Step m t) (d : KLRAlgebra Q g) : belowAct C lamPlus j ρ
      (StendhalAlgebra.flip Q lamPlus (StendhalAlgebra.down Q lamPlus (step x h)))
      (cutVector k κ (belowCut g x) (φ d)) = 0 := by
  rw [belowAct_flip_single ρ (cutRep_down C Q lamPlus _ _)]
  by_cases h1 : (insertTriple x s).kappa = belowCut g x
  · rw [if_pos h1]
    have h2 := h.kappa_eq
    have h3 := kappa_insertTriple_eq_iff.1 h1
    have h6 := (t.kappa m).isLt
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · have h4 : (s.kappa 0 : ℕ) = 0 := by rw [h3]; rfl
      have h5 : 0 < Multiset.card g := by omega
      have h7 : (if redEnd j 0 = j.succ then 0 else lamPlus (redEnd j 0)
          ((insertTriple x s).seq (step x h).strand)) = lamPlus j.castSucc (s.seq ⟨0, h5⟩) :=
        (if_neg (Fin.castSucc_lt_succ : j.castSucc < _).ne).trans (congrArg (lamPlus j.castSucc)
          ((congrArg _ (strand x h)).trans ((seq_place x s _).trans (congrArg s.seq (Fin.ext h4)))))
      rw [h7, kappa_redEnd, h4]
      refine (congrArg _ ((hφ.psi_dotAt_pow_mul_idem s.seq h5 _ d).trans
        (hφJ _ (hJ.first _ _ (label_of_lt _ h5) _)))).trans (map_zero _)
    · have h4 : (s.kappa 1 : ℕ) = Multiset.card g := by rw [h3]; rfl
      omega
  · rw [if_neg h1]

/-- **The diagrams of a box** below a cap. -/
theorem belowAct_flip_insertDiagram [DecidableEq (StendhalTriple (capPair lamPlus j) g)]
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) g)) (d : KLRAlgebra Q g) :
    belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus (Stendhal.insertDiagram x v))
        (cutVector k κ (belowCut g x) (φ d)) =
      cutVector k κ (belowCut g x) (φ (psi Q g (FreeAlgebra.lift k betweenLetter v) * d)) := by
  induction v using FreeAlgebra.induction generalizing d with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, map_smul, StendhalAlgebra.flip_one, map_smul, map_one,
      LinearMap.smul_apply, Module.End.one_apply, map_smul, KLRAlgebra.psi_one, smul_mul_assoc,
      one_mul, map_smul, map_smul]
  | grade1 y =>
    have key : ∀ {s : StendhalTriple (capPair lamPlus j) g} {b} {c : KLRAlgebra Q (ν + g)}
        {c' : KLRAlgebra Q g}, cutRep C Q lamPlus (· = j.succ) b =
          Matrix.single (insertTriple x s).kappa (insertTriple x s).kappa c →
        ρ (psi Q _ c) (φ d) = φ (psi Q _ c' * d) →
        belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus b)
            (cutVector k κ (belowCut g x) (φ d)) = cutVector k κ (belowCut g x)
              (φ (psi Q _ (if s = between lamPlus j s.seq then c' else 0) * d)) := fun hb h => by
      rw [belowAct_flip_single ρ hb]
      split_ifs with h1 h2 h2
      · rw [h1, h]
      · exact absurd (kappa_insertTriple_eq_iff.1 h1) h2
      · exact absurd (kappa_insertTriple_eq_iff.2 h2) h1
      · rw [map_zero, zero_mul, map_zero, map_zero]
    have h0 : cutVector k κ (belowCut g x) (φ (psi Q g 0 * d)) = 0 := by
      rw [map_zero, zero_mul, map_zero, map_zero]
    rw [Stendhal.insertDiagram_eq, FreeAlgebra.lift_ι_apply]
    rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
    · refine (congrArg (fun b => belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (StendhalAlgebra.mk Q _ b)) _) (frameMap_idemF x s)).trans
          (key (cutRep_idem C Q lamPlus _ _) ?_)
      rw [KLRAlgebra.psi_idem, KLRAlgebra.psi_idem]
      exact hφ.idem s.seq d
    · refine (congrArg (fun b => belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (StendhalAlgebra.mk Q _ b)) _) (frameMap_dotF x a s)).trans
          (key (cutRep_dot C Q lamPlus _ _ _) ?_)
      have h1 := hφ.psi_dotAt_pow_mul_idem s.seq a.isLt 1 d
      rw [pow_one, pow_one, ← mul_assoc, KLRAlgebra.dotAt_val, KLRAlgebra.dotSum_mul_idem] at h1
      rw [KLRAlgebra.psi_dot Q a s.seq, ← h1, ← KLRAlgebra.dotSum_mul_idem, ← KLRAlgebra.dotAt_val]
      rfl
    · refine (congrArg (fun b => belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (StendhalAlgebra.mk Q _ b)) _) (frameMap_crossF x a s h)).trans
          (key (c' := KLRAlgebra.cross Q a s.seq) (cutRep_cross C Q lamPlus _ _ _ _) ?_)
      have ha := a.isLt
      rw [← KLRAlgebra.crossSum_mul_idem, ← KLRAlgebra.crossSum_mul_idem, KLRAlgebra.psi_mul,
        KLRAlgebra.psi_mul, KLRAlgebra.psi_idem, KLRAlgebra.psi_idem, KLRAlgebra.psi_crossSum,
        KLRAlgebra.psi_crossSum, map_mul, Module.End.mul_apply, mul_assoc,
        ← KLRAlgebra.tau_of_lt Q a.isLt, ← hφ.idem, ← hφ.tau a (by omega),
        KLRAlgebra.tau_of_lt Q (by rw [Multiset.card_add]; have := pos_le x; omega)]
      rfl
    · exact ((congrArg (fun b => belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (StendhalAlgebra.mk Q _ b)) _) (frameMap_upF x h)).trans
          (belowAct_flip_up hφ hJ hφJ κ h d)).trans h0.symm
    · exact ((congrArg (fun b => belowAct C lamPlus j ρ (StendhalAlgebra.flip Q lamPlus
        (StendhalAlgebra.mk Q _ b)) _) (frameMap_downF x h)).trans
          (belowAct_flip_down hφ hJ hφJ κ h d)).trans h0.symm
  | mul a b ha hb =>
    rw [map_mul, StendhalAlgebra.flip_mul, map_mul, Module.End.mul_apply, ha, hb,
      map_mul (FreeAlgebra.lift k betweenLetter), KLRAlgebra.psi_mul, mul_assoc]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, ha, hb, map_add, map_add, add_mul, map_add,
      map_add]

end Placed

end Cap

end FurtherNotions.Webster
