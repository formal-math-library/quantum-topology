/-
There is exactly one cabling directed system at each class.
-/
import Canon.Lemmas.Lasagna.CabledHomology.Multiplicity
import Canon.Lemmas.Lasagna.CablingDirectedSystem.Average
import Canon.StatementNotions.CabledColimit

/-!
# There is exactly one cabling directed system at each class

For any lasagna algebra, let the parallels of each cable of a framed link be permuted by a group,
and let each of these permutations and each dotted annulus act by exactly one map.  If the maps of
the annuli commute with the permutations and with each other, up to permutations, then their
averages commute and are the generating arrows of exactly one functor.

## Main results

* `Lasagna.existsUnique_isCablingDirectedSystem`: the cabling directed system.
-/

open scoped Manifold DirectSum
open Metric StatementNotions StatementNotions.CabledColimit

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {R : Type w} [CommRing R] {A : Theory.{v} R 2} {T : Knot.Tube L} {α : Fin m → ℤ}

/-- Linear maps between the homologies of the cables define one of their sum. -/
theorem exists_cableSum_end (s : Multiplicity α → Multiplicity α) (t : ℤ × ℤ → ℤ × ℤ)
    (g : ∀ (k : Multiplicity α) d, A.space (cable T k.1) d →ₗ[R] A.space (cable T (s k).1) (t d)) :
    ∃ F : Module.End R (CableSum A T α), ∀ k d x,
      F (cableClass A T k d x) = cableClass A T (s k) (t d) (g k d x) := by
  refine ⟨DirectSum.toModule R _ _ fun q => (DirectSum.lof R _
    (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (s q.1, t q.2)).comp
      (g q.1 q.2), fun k d x => ?_⟩
  rw [cableClass, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- The bidegree of a class after a further pair of parallels. -/
theorem degree_addPair (p : ℤ × ℤ) (k : Multiplicity α) (i : Fin m) :
    p + (0, ∑ i, ((k.1.1 i : ℤ) + k.1.2 i)) + (0, 2 * (((2 : ℕ) : ℤ) - 1)) =
      p + (0, ∑ j, (((k.addPair i).1.1 j : ℤ) + (k.addPair i).1.2 j)) := by
  have : ∑ j, (((k.addPair i).1.1 j : ℤ) + (k.addPair i).1.2 j) =
      ∑ j, ((k.1.1 j : ℤ) + k.1.2 j) + 2 := by
    simp [Multiplicity.addPair, addPair, Finset.sum_add_distrib, Pi.single_apply]
    ring
  refine Prod.ext (by simp) ?_
  simp only [Prod.snd_add, this]
  ring

variable (A T) in
/-- Linear maps of every bidegree from a cable to that with a further pair of parallels. -/
abbrev PairMap (k : Multiplicity α) (i : Fin m) : Type _ :=
  ∀ d : ℤ × ℤ, A.space (cable T k.1) d →ₗ[R]
    A.space (cable T (k.addPair i).1) (d + (0, 2 * (((2 : ℕ) : ℤ) - 1)))

variable {G : ∀ k : (Fin m → ℕ) × (Fin m → ℕ),
  Subgroup (∀ i, Equiv.Perm (Fin (k.1 i) ⊕ Fin (k.2 i)))}

variable (A T G) in
/-- The part of bidegree `p` of the value of the cabling directed system at the cable `k`. -/
abbrev SystemPart (p : ℤ × ℤ) (k : Multiplicity α) :
    Submodule R (A.space (cable T k.1) (p + (0, ∑ i, ((k.1.1 i : ℤ) + k.1.2 i)))) :=
  symmetrizedKhR.InTheory A T k.1 (G k.1) (p + (0, ∑ i, ((k.1.1 i : ℤ) + k.1.2 i)))

/-- **There is exactly one cabling directed system** at each class where permutations of the
parallels and dotted annuli act by exactly one map each, and the maps of the annuli commute, up to
permutations, with the permutations and with each other. -/
theorem existsUnique_isCablingDirectedSystem
    (hG : ∀ k : Multiplicity α, IsUnit (Nat.card (G k.1) : R))
    (hσ : ∀ k : Multiplicity α, ∀ σ ∈ G k.1, ∃! f, IsStrandPermutation.InTheory A T σ f)
    (hψ : ∀ (k : Multiplicity α) i, ∃! ψ : PairMap A T k i, IsPairInsertion.InTheory A T i ψ)
    (hσψ : ∀ (k : Multiplicity α) i (ψ : PairMap A T k i), IsPairInsertion.InTheory A T i ψ →
      ∀ σ ∈ G k.1, ∀ f, IsStrandPermutation.InTheory A T σ f →
        ∃ τ ∈ G (k.addPair i).1, ∃ g, IsStrandPermutation.InTheory A T τ g ∧
          ∀ d v, ψ d (f d v) = g _ (ψ d v))
    (hψψ : ∀ (k : Multiplicity α) i j (ψ : PairMap A T k i) (χ : PairMap A T (k.addPair i) j)
      (ψ' : PairMap A T k j) (χ' : PairMap A T (k.addPair j) i),
      IsPairInsertion.InTheory A T i ψ → IsPairInsertion.InTheory A T j χ →
      IsPairInsertion.InTheory A T j ψ' → IsPairInsertion.InTheory A T i χ' →
        ∃ τ ∈ G ((k.addPair i).addPair j).1, ∃ g, IsStrandPermutation.InTheory A T τ g ∧
          ∀ d v, cableClass A T ((k.addPair i).addPair j) _ (g _ (χ _ (ψ d v))) =
            cableClass A T ((k.addPair j).addPair i) _ (χ' _ (ψ' d v))) :
    ∃! φ, IsCablingDirectedSystem.InTheory A T G α φ := by
  choose a ha haf _ hag using fun k : Multiplicity α => exists_average (hG k) (hσ k)
  choose ψ hi hu using hψ
  -- the averages and the annuli as endomorphisms of the sum of the cables
  obtain ⟨P, hP⟩ := exists_cableSum_end (A := A) (T := T) (α := α) id id a
  choose Q hQ using fun i => exists_cableSum_end (A := A) (T := T) (α := α) (·.addPair i)
    (· + (0, 2 * (((2 : ℕ) : ℤ) - 1))) (fun k => ψ k i)
  have hPQ : ∀ i w, P (Q i (P w)) = P (Q i w) := by
    intro i w
    induction w using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw]
    | of q x =>
      change P (Q i (P (cableClass A T q.1 q.2 x))) = P (Q i (cableClass A T q.1 q.2 x))
      rw [hP, hQ, hQ, hP, hP]
      refine congrArg _ (hag q.1 q.2 _ (a (q.1.addPair i) _ ∘ₗ ψ q.1 i q.2)
        (fun σ hσ f hf y => ?_) x)
      obtain ⟨τ, hτ, g, hg, e⟩ := hσψ q.1 i _ (hi q.1 i) σ hσ f hf
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
      exact LinearMap.congr_fun (congrFun (haf _ τ hτ g hg).2 _) _
  have hQQ : ∀ i j w, P (Q j (Q i w)) = P (Q i (Q j w)) := by
    intro i j w
    induction w using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add v w hv hw => simp only [map_add, hv, hw]
    | of q x =>
      change P (Q j (Q i (cableClass A T q.1 q.2 x))) = P (Q i (Q j (cableClass A T q.1 q.2 x)))
      obtain ⟨τ, hτ, g, hg, e⟩ := hψψ q.1 i j _ _ _ _ (hi q.1 i) (hi _ j) (hi q.1 j) (hi _ i)
      rw [hQ, hQ, hQ, hQ, ← e, hP, hP]
      exact congrArg _ (LinearMap.congr_fun (congrFun (haf _ τ hτ g hg).2 _) _).symm
  -- a class of any degree `d` and its average
  have key : ∀ (p : ℤ × ℤ) (k : Multiplicity α) (d : ℤ × ℤ),
      d = p + (0, ∑ i, ((k.1.1 i : ℤ) + k.1.2 i)) →
      ∃ g : A.space (cable T k.1) d →ₗ[R] SystemPart A T G p k, ∀ x,
        DirectSum.of (fun d => A.space (cable T k.1) d) _ (g x).1 =
          DirectSum.of (fun d => A.space (cable T k.1) d) d (a k d x) := by
    rintro p k _ rfl
    exact ⟨(a k _).codRestrict _ fun x σ hσ f hf =>
      LinearMap.congr_fun (congrFun (haf k σ hσ f hf).1 _) x, fun _ => rfl⟩
  choose c hc using fun p k i => key p (Multiplicity.addPair k i) _ (degree_addPair p k i)
  let U (p : ℤ × ℤ) (k : Multiplicity α) := SystemPart A T G p k
  let f (p k i) : U p k →ₗ[R] U p (k.addPair i) := c p k i ∘ₗ ψ k i _ ∘ₗ (U p k).subtype
  have hf : ∀ p k i (v : U p k), DirectSum.of (fun d => A.space (cable T (k.addPair i).1) d) _
      (f p k i v).1 = DirectSum.of (fun d => A.space (cable T (k.addPair i).1) d) _
        (a (k.addPair i) _ (ψ k i _ v.1)) := fun p k i v => hc p k i _
  have hf' : ∀ p k i (v : U p k), cableClass A T (k.addPair i) _ (f p k i v).1 =
      P (Q i (cableClass A T k _ v.1)) := fun p k i v => by
    have h := congrArg (DirectSum.toAddMonoid fun d =>
      DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2)
        (k.addPair i, d)) (hf p k i v)
    rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of] at h
    rw [hQ, hP]
    exact h
  have inj : ∀ (p : ℤ × ℤ) (l l' : Multiplicity α) (_ : l = l') (x : U p l) (y : U p l'),
      cableClass A T l _ x.1 = cableClass A T l' _ y.1 →
        DirectSum.of (fun k => U p k) l x = DirectSum.of (fun k => U p k) l' y := by
    rintro p l _ rfl x y h
    exact congrArg _ (Subtype.ext (DirectSum.of_injective (β := fun q : Multiplicity α × (ℤ × ℤ) =>
      A.space (cable T q.1.1) q.2) (l, _) h))
  choose φ hφ hφu using fun p => Multiplicity.existsUnique_directedSystem (U := fun k => U p k)
    (f p) fun k i j v => inj p _ _ (Subtype.ext (Prod.ext (add_right_comm _ _ _)
      (add_right_comm _ _ _))) _ _ (by rw [hf', hf', hf', hf', hPQ, hPQ, hQQ])
  refine ⟨φ, ⟨fun p => (hφ p).1, fun k i h => ⟨ψ k i, hi k i, fun p v => (ha _).2 ?_⟩⟩,
    fun φ' hφ' => funext fun p => hφu p _ ⟨hφ'.1 p, fun k i h => LinearMap.ext fun v =>
      Subtype.ext (DirectSum.of_injective
        (β := fun d => A.space (cable T (k.addPair i).1) d) _ ?_)⟩⟩
  · rw [(hφ p).2 k i h]
    exact hf p k i v
  · obtain ⟨ψ', hψ', h'⟩ := hφ'.2 k i h
    obtain rfl := hu k i ψ' hψ'
    exact ((ha _).1 (h' p v)).trans (hf p k i v).symm

end Lasagna
