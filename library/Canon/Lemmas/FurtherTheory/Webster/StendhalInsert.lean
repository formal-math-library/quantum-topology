import Canon.Lemmas.KhovanovStudies.Webster.InsertDescent

/-!
# Diagrams placed below a cap, before violated diagrams are killed

In `T̃^{λ⁺}` a generating diagram of `T̃^{(μ, μ*)}` goes, below the maximum of a cap, to the
generating diagram with the same picture and the strands outside straight.

## Main results

* `FoamCat.Webster.Stendhal.insertDiagram_eq`: a placed diagram is the class of its picture.
* `FoamCat.Webster.Stendhal.exists_hom_insertDiagram`: cut by the idempotent of the arrangements
  below the maximum, the placed diagrams satisfy the local relations of `T̃^{(μ, μ*)}`.
* `FoamCat.Webster.Stendhal.capTensor_insertDiagram_congr`: so below a cap a placed combination of
  diagrams only depends on its class.
-/

universe u v

namespace FoamCat.Webster.Stendhal

open KLR FloerLinks.Webster.InsertDescent
open KLR.StendhalAlgebra (Gen idemF)

section At

variable {I : Type u} {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) {n : ℕ}
  {lam : Fin n → I → ℕ} {μ : Multiset I} {s t : StendhalTriple lam μ}

/-- The dot of one arrangement. -/
theorem dotAt_mul_idem (b : Fin (Multiset.card μ)) :
    dotAt Q lam b * StendhalAlgebra.idem Q lam s = StendhalAlgebra.dot Q lam b s := by
  classical
  rw [dotAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single s (fun u _ hu => ?_)
    (fun h => absurd (Finset.mem_univ s) h)).trans (StendhalAlgebra.dot_mul_idem Q _ _ _))
  rw [← StendhalAlgebra.dot_mul_idem Q _ _ u, mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ hu,
    mul_zero]

/-- The crossing of one arrangement. -/
theorem crossAt_mul_idem {b : Fin (Multiset.card μ - 1)} (h : s.Adjacent b) :
    crossAt Q lam b * StendhalAlgebra.idem Q lam s = StendhalAlgebra.cross Q lam b s h := by
  classical
  rw [crossAt, dif_pos b.isLt, finsum_eq_sum_of_fintype]
  refine (Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single ⟨s, h⟩ (fun u _ hu => ?_)
    (fun h' => absurd (Finset.mem_univ _) h')).trans (StendhalAlgebra.cross_mul_idem Q lam _ s h))
  rw [← StendhalAlgebra.cross_mul_idem Q lam _ u.1 u.2, mul_assoc,
    StendhalAlgebra.idem_mul_idem_of_ne Q _ fun e => hu (Subtype.ext e), mul_zero]

/-- Between the two arrangements of a step only its own crossing is left. -/
theorem idem_mul_redAt_mul_idem {m : Fin n} (h : s.Step m t) :
    StendhalAlgebra.idem Q lam t * redAt Q lam m * StendhalAlgebra.idem Q lam s =
        StendhalAlgebra.up Q lam h ∧
      StendhalAlgebra.idem Q lam s * redAt Q lam m * StendhalAlgebra.idem Q lam t =
        StendhalAlgebra.down Q lam h := by
  classical
  have hzero : ∀ {a b a' b' : StendhalTriple lam μ} (X : StendhalAlgebra Q lam μ),
      a ≠ a' ∨ b' ≠ b → StendhalAlgebra.idem Q lam a * (StendhalAlgebra.idem Q lam a' * X *
        StendhalAlgebra.idem Q lam b') * StendhalAlgebra.idem Q lam b = 0 := by
    rintro a b a' b' X (z | z)
    · simp only [← mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ z, zero_mul]
    · simp only [mul_assoc, StendhalAlgebra.idem_mul_idem_of_ne Q _ z, mul_zero]
  refine ⟨?_, ?_⟩ <;>
  · rw [redAt, finsum_eq_sum_of_fintype]
    refine ((congrArg (· * _) (Finset.mul_sum _ _ _)).trans (Finset.sum_mul _ _ _)).trans
      ((Finset.sum_eq_single ⟨(s, t), h⟩ (fun y _ hy => ?_)
        (fun h => absurd (Finset.mem_univ _) h)).trans ?_)
    · obtain ⟨⟨a, b⟩, hab⟩ := y
      rw [mul_add, add_mul, ← StendhalAlgebra.idem_mul_up_mul_idem Q _ hab,
        ← StendhalAlgebra.idem_mul_down_mul_idem Q _ hab, hzero _ ?_, hzero _ ?_, add_zero]
      all_goals
        by_contra hc
        push Not at hc
        obtain ⟨rfl, rfl⟩ := hc
        first
          | exact hy rfl
          | exact not_step_back h hab
    · rw [mul_add, add_mul, ← StendhalAlgebra.idem_mul_up_mul_idem Q _ h,
        ← StendhalAlgebra.idem_mul_down_mul_idem Q _ h]
      first
        | rw [hzero (StendhalAlgebra.down Q lam h) (Or.inl (step_ne h).symm), add_zero]
        | rw [hzero (StendhalAlgebra.up Q lam h) (Or.inl (step_ne h)), zero_add]
      simp only [← mul_assoc, StendhalAlgebra.idem_mul_idem]
      simp only [mul_assoc, StendhalAlgebra.idem_mul_idem]

end At

variable {I : Type u} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν g : Multiset I}
  {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k) (x : CapPlace lamPlus j ν)

/-- A diagram placed below the maximum of a cap is the class of its picture. -/
theorem insertDiagram_eq (v : FreeAlgebra k (Gen (capPair lamPlus j) g)) :
    insertDiagram (Q := Q) x v = StendhalAlgebra.mk Q lamPlus (frameMap x v) := by
  refine AlgHom.congr_fun (φ₂ := (StendhalAlgebra.mk Q lamPlus).comp (frameMap x))
    (FreeAlgebra.hom_ext (funext fun y => ?_)) v
  refine (FreeAlgebra.lift_ι_apply _ _).trans
    (.trans ?_ (congrArg (StendhalAlgebra.mk Q lamPlus) (FreeAlgebra.lift_ι_apply _ y).symm))
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · rfl
  · exact dotAt_mul_idem Q (place x a)
  · exact crossAt_mul_idem Q (adjacent x h)
  · exact (idem_mul_redAt_mul_idem Q (step x h)).1
  · exact (idem_mul_redAt_mul_idem Q (step x h)).2

/-- Below the maximum of a cap the local relations hold, except that the straight diagrams add up to
the idempotent of the arrangements there. -/
theorem insertDiagram_rel {p q : FreeAlgebra k (Gen (capPair lamPlus j) g)}
    (h : StendhalAlgebra.Rel Q (capPair lamPlus j) g p q) :
    insertDiagram (Q := Q) x p = insertDiagram x q ∨
      (p = ∑ᶠ s : StendhalTriple (capPair lamPlus j) g, idemF s ∧ q = 1) := by
  rw [insertDiagram_eq, insertDiagram_eq]
  exact (frameMap_rel x Q h).imp_left fun h => StendhalAlgebra.mk_rel Q lamPlus h

variable (g) in
/-- The idempotent of the arrangements below the maximum of a cap. -/
noncomputable def frameIdem : StendhalAlgebra Q lamPlus (ν + g) :=
  ∑ᶠ s : StendhalTriple (capPair lamPlus j) g, StendhalAlgebra.idem Q lamPlus (insertTriple x s)

/-- It fixes the arrangements there. -/
theorem frameIdem_mul_idem (s : StendhalTriple (capPair lamPlus j) g) :
    frameIdem g Q x * StendhalAlgebra.idem Q lamPlus (insertTriple x s) =
        StendhalAlgebra.idem Q lamPlus (insertTriple x s) ∧
      StendhalAlgebra.idem Q lamPlus (insertTriple x s) * frameIdem g Q x =
        StendhalAlgebra.idem Q lamPlus (insertTriple x s) := by
  classical
  have hz : ∀ {a b : StendhalTriple (capPair lamPlus j) g}, a ≠ b →
      StendhalAlgebra.idem Q lamPlus (insertTriple x a) *
        StendhalAlgebra.idem Q lamPlus (insertTriple x b) = 0 := fun h =>
    StendhalAlgebra.idem_mul_idem_of_ne Q _ ((insertTriple_injective x).ne h)
  have hs := StendhalAlgebra.idem_mul_idem Q lamPlus (insertTriple x s)
  rw [frameIdem, finsum_eq_sum_of_fintype]
  exact ⟨(Finset.sum_mul _ _ _).trans ((Finset.sum_eq_single s (fun u _ hu => hz hu)
      (fun h => absurd (Finset.mem_univ s) h)).trans hs),
    (Finset.mul_sum _ _ _).trans ((Finset.sum_eq_single s (fun u _ hu => hz hu.symm)
      (fun h => absurd (Finset.mem_univ s) h)).trans hs)⟩

/-- It is idempotent. -/
theorem frameIdem_mul_self : frameIdem g Q x * frameIdem g Q x = frameIdem g Q x := by
  classical
  conv_lhs => arg 2; rw [frameIdem, finsum_eq_sum_of_fintype]
  exact (Finset.mul_sum _ _ _).trans ((Finset.sum_congr rfl fun s _ =>
    (frameIdem_mul_idem Q x s).1).trans (finsum_eq_sum_of_fintype _).symm)

/-- It commutes with the placed generators. -/
theorem insertGen_mul_frameIdem (y : Gen (capPair lamPlus j) g) :
    insertGen (Q := Q) x y * frameIdem g Q x = frameIdem g Q x * insertGen x y := by
  have key : ∀ {X} {s t : StendhalTriple (capPair lamPlus j) g},
      StendhalAlgebra.idem Q lamPlus (insertTriple x t) * X = X →
        X * StendhalAlgebra.idem Q lamPlus (insertTriple x s) = X →
          X * frameIdem g Q x = frameIdem g Q x * X := fun {X s t} ht hs => by
    rw [← hs, mul_assoc, (frameIdem_mul_idem Q x s).2, hs, ← ht, ← mul_assoc,
      (frameIdem_mul_idem Q x t).1]
  have hid := StendhalAlgebra.idem_mul_idem (ν := ν + g) Q lamPlus
  have hred : ∀ X s t, StendhalAlgebra.idem Q lamPlus (ν := ν + g) t *
      (StendhalAlgebra.idem Q lamPlus t * X * StendhalAlgebra.idem Q lamPlus s) =
        StendhalAlgebra.idem Q lamPlus t * X * StendhalAlgebra.idem Q lamPlus s ∧
      StendhalAlgebra.idem Q lamPlus t * X * StendhalAlgebra.idem Q lamPlus s *
        StendhalAlgebra.idem Q lamPlus s =
          StendhalAlgebra.idem Q lamPlus t * X * StendhalAlgebra.idem Q lamPlus s := fun X s t =>
    ⟨by rw [← mul_assoc, ← mul_assoc, hid], by rw [mul_assoc, hid]⟩
  rcases y with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact key (hid _) (hid _)
  · rw [show insertGen (Q := Q) x (.inr (.inl (a, s))) =
      StendhalAlgebra.dot Q lamPlus (place x a) (insertTriple x s) from
        dotAt_mul_idem Q (place x a)]
    exact key (StendhalAlgebra.idem_mul_dot Q _ _ _) (StendhalAlgebra.dot_mul_idem Q _ _ _)
  · rw [show insertGen (Q := Q) x (.inr (.inr (.inl ⟨(a, s), h⟩))) =
      StendhalAlgebra.cross Q lamPlus (pair x a) (insertTriple x s) (adjacent x h) from
        crossAt_mul_idem Q (adjacent x h)]
    refine key (t := s.swap a) ?_ (StendhalAlgebra.cross_mul_idem Q _ _ _ _)
    rw [insertTriple_swap]
    exact StendhalAlgebra.idem_mul_cross Q _ _ _ _
  · exact key (hred _ _ _).1 (hred _ _ _).2
  · exact key (hred _ _ _).1 (hred _ _ _).2

/-- Cut by the idempotent of the arrangements below the maximum, the placed diagrams satisfy all the
local relations of `T̃^{(μ, μ*)}`. -/
theorem exists_hom_insertDiagram :
    ∃ Φ : StendhalAlgebra Q (capPair lamPlus j) g →ₙₐ[k] StendhalAlgebra Q lamPlus (ν + g),
      ∀ v, Φ (StendhalAlgebra.mk Q _ v) = insertDiagram x v * frameIdem g Q x := by
  classical
  refine ⟨(KLRAlgebra.quotLift (StendhalAlgebra.Rel Q (capPair lamPlus j) g)
    (KLRAlgebra.freeCut (insertGen (Q := Q) x) (frameIdem g Q x) (frameIdem_mul_self Q x)
      (insertGen_mul_frameIdem Q x)) fun p q h => ?_ :),
    fun v => KLRAlgebra.quotLift_mk (StendhalAlgebra.Rel Q (capPair lamPlus j) g) _ _ v⟩
  show insertDiagram (Q := Q) x p * frameIdem g Q x = insertDiagram x q * frameIdem g Q x
  rcases insertDiagram_rel Q x h with h | ⟨rfl, rfl⟩
  · rw [h]
  · rw [map_one, one_mul, finsum_eq_sum_of_fintype, map_sum]
    refine (congrArg (· * _) ((Finset.sum_congr rfl fun s _ => ?_).trans
      (finsum_eq_sum_of_fintype _).symm)).trans (frameIdem_mul_self Q x)
    exact FreeAlgebra.lift_ι_apply _ _

variable (C : QuantumGroup.CartanDatum I) (w : List I)

/-- Below a cap a placed combination of diagrams only depends on its class in `T̃^{(μ, μ*)}`. -/
theorem capTensor_insertDiagram_congr (a : StendhalAlgebra Q (lamPlus ∘ gapSkip j) ν)
    {v v' : FreeAlgebra k (Gen (capPair lamPlus j) (capContent C w lamPlus j))}
    (h : StendhalAlgebra.mk Q _ v = StendhalAlgebra.mk Q _ v') :
    capTensor C Q w a x (insertDiagram x v) = capTensor C Q w a x (insertDiagram x v') := by
  obtain ⟨Φ, hΦ⟩ := exists_hom_insertDiagram (g := capContent C w lamPlus j) Q x
  have hcap : capIdem C Q w x * frameIdem (capContent C w lamPlus j) Q x = capIdem C Q w x := by
    classical
    rw [capIdem, finsum_eq_sum_of_fintype]
    exact (Finset.sum_mul _ _ _).trans
      (Finset.sum_congr rfl fun s _ => (frameIdem_mul_idem Q x s.1).2)
  have key : ∀ v, capIdem C Q w x * insertDiagram x v =
      capIdem C Q w x * Φ (StendhalAlgebra.mk Q _ v) := fun v => by
    rw [hΦ, insertDiagram, KLRAlgebra.freeLift_comm _ _ (insertGen_mul_frameIdem Q x), ← mul_assoc,
      hcap]
  rw [capTensor, capTensor, key, key, h]

end FoamCat.Webster.Stendhal
