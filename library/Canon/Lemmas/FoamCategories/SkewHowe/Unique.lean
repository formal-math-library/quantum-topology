/-
There is exactly one skew Howe functor from the idempotented quantum group of gl_m to webs.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.Exists

/-!
# Uniqueness of the skew Howe functor

The products of divided powers span the morphism spaces of `U̇_q(gl_m)`, and the values on them are
composites of ladders.

* `FoamCat.nonempty_unique_skewHoweFunctor`: there is exactly one skew Howe functor for all `n` and
  `m`.
-/

open CategoryTheory QuantumGroup

namespace FoamCat

variable {n m : ℕ}

/-- Two skew Howe functors agree on the products of divided powers. -/
theorem SkewHoweFunctor.map_divWord_eq (S T : SkewHoweFunctor n m) (lam : Fin m → ℤ) :
    ∀ (w : List (ℤˣ × Fin (m - 1) × ℕ)) (mu : Fin m → ℤ)
      (hw : lam + Udot.wtDiv (ReductiveDatum.gl m).root w = mu),
      S.map lam mu (UdotOver.divWord (glCartan m) _ (ReductiveDatum.gl m).coroot (RatFunc ℚ)
          Udot.indeterminate w lam mu hw) =
        T.map lam mu (UdotOver.divWord (glCartan m) _ (ReductiveDatum.gl m).coroot (RatFunc ℚ)
          Udot.indeterminate w lam mu hw)
  | [], mu, hw => by
    obtain rfl : lam = mu := by simpa [Udot.wtDiv] using hw
    rw [UdotOver.divWord_nil]
    by_cases hb : IsBounded n lam
    · rw [S.map_one lam hb, T.map_one lam hb]
    · rw [S.map_of_not_bounded _ _ fun h => hb h.1, T.map_of_not_bounded _ _ fun h => hb h.1]
  | (e, i, r) :: w, mu, hw => by
    have hs : lam + Udot.wtDiv (ReductiveDatum.gl m).root w +
        ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu := by
      rw [← hw, UdotOver.wtDiv_cons, add_assoc, add_comm (Udot.wtDiv _ w)]
    have h := UdotOver.comp_divWord (glCartan m) (ReductiveDatum.gl m).root
      (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam _ mu [(e, i, r)] w
      (by simpa [Udot.wtDiv] using hs) rfl hw
    refine (congrArg (S.map lam mu) h.symm).trans (((S.map_comp _ _ _ _ _).trans ?_).trans
      ((T.map_comp _ _ _ _ _).symm.trans (congrArg (T.map lam mu) h)))
    exact congrArg₂ (· ≫ ·) (S.map_divWord_eq T lam w _ rfl)
      ((S.map_power r e i _ mu hs).trans (T.map_power r e i _ mu hs).symm)

/-- There is at most one skew Howe functor. -/
instance : Subsingleton (SkewHoweFunctor n m) where
  allEq S T := by
    have h : S.map = T.map := by
      funext lam mu
      refine LinearMap.ext fun x => ?_
      have hle : UdotOver.homSubmodule (glCartan m) (ReductiveDatum.gl m).root
          (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu ≤
            (LinearMap.eqLocus (S.map lam mu) (T.map lam mu)).map (Submodule.subtype _) := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨v, hv, rfl⟩
        refine ⟨_, S.map_divWord_eq T lam (v.map fun s => (s.1, s.2, 1)) mu ?_, ?_⟩
        · simpa [Udot.wtDiv, UdotOver.wt, Function.comp_def] using hv
        · exact congrArg (UdotOver.mkFrom _ _ _ _ _ lam) (by
            simp [UdotOver.divWordFree, UdotOver.word, Function.comp_def, dividedPower_one])
      obtain ⟨y, hy, hyx⟩ := hle x.2
      obtain rfl : y = x := Subtype.ext hyx
      exact hy
    cases S
    cases T
    cases h
    rfl

/-- There is exactly one skew Howe functor from `U̇_q(gl_m)` to `SL_n` webs. -/
theorem nonempty_unique_skewHoweFunctor (n m : ℕ) : Nonempty (Unique (SkewHoweFunctor n m)) :=
  unique_iff_subsingleton_and_nonempty _ |>.2 ⟨inferInstance, nonempty_skewHoweFunctor n m⟩

end FoamCat
