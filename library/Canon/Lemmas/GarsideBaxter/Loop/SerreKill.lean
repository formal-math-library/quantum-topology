/-
The radical of the form on words evaluates to zero at a family with the Serre relations.
-/
import Canon.Lemmas.QuantumGroup.GabberKac.Restrict

/-!
# The radical and the Serre relations

For `q` not a root of unity the radical is the span of the Serre elements, so it evaluates to zero
at every family of elements of an algebra that satisfies the Serre relations.

## Main statements

* `GarsideBaxter.eval_eq_zero_of_qSerre`.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.Triangular

variable {J : Type*} [DecidableEq J] {k : Type*} [Field k] {q : kˣ}
  {D : CartanDatum J} {A : Type*} [Ring A] [Algebra k A]

/-- **A family with the Serre relations kills the radical.** -/
theorem eval_eq_zero_of_qSerre (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {E : J → A}
    (hE : ∀ a b, a ≠ b → qSerre k (q ^ D.d a) (D.serreExp a b) (E a) (E b) = 0)
    {s : List J →₀ k} (hs : s ∈ Words.radical q D) : Words.eval E s = 0 := by
  set R := RootDatum.rootLattice D
  refine (Submodule.span_le.2 ?_ : serreSub (Uq.serreDatum k q R) k ≤
    LinearMap.ker (Words.eval E)) (Words.radical_le_serreSub q R hq hs)
  rintro _ ⟨a, b, hab, w, y, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have hc : ∀ (l : J) (x : List J →₀ k),
      Words.eval E (fOp k k l x) = LinearMap.mulLeft k (E l) (Words.eval E x) :=
    fun l x => Words.eval_consL E l x
  induction w with
  | nil =>
    rw [List.map_nil, List.prod_nil, Module.End.one_apply, SerreDatum.serre,
      twAd_intertwine (Words.eval E) (x' := LinearMap.mulLeft k (E a))
        (z' := LinearMap.mulLeft k (E b)) (hc a) (hc b)]
    change (Uq.serreDatum k q R).serre a b (LinearMap.mulLeft k (E a))
      (LinearMap.mulLeft k (E b)) (Words.eval E y) = 0
    rw [Uq.serreDatum_serre hab]
    have h := congrArg (Algebra.lmul k A) (hE a b hab)
    rw [map_qSerre, map_zero] at h
    exact LinearMap.congr_fun h _
  | cons l w ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, hc, ih, map_zero]

end GarsideBaxter
