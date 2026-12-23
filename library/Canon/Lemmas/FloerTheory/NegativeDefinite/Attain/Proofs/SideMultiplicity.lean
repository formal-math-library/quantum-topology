/-
Lemmas only: discs between equal turn values have equal multiplicities on the two sides.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.TurnLifts
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges
import Canon.Lemmas.FloerAnalysis.Stab.ModelTurns

/-!
# No jump between equal turn values

A map to the circle that turns only along one circle `c l` of the last family gives every point of
the two tori a number.  A disc between points of equal numbers makes no whole turn along `c l`, so
at an angle which its ends do not separate it has the same multiplicity on both sides.

## Main results

* `FloerTheory.NegativeDefinite.eventually_multiplicity_sides`: the two multiplicities agree.
-/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
  FloerAnalysis.Surgery
open scoped Real Topology

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a c : Fin d → Circle → S} {v v' : SymmetricProductSpace S d}

/-- **No jump between equal values.**  A disc between points of equal values has the same
multiplicity on the two sides of `c l` at every angle off the first family that the lifts of its
ends do not separate. -/
theorem eventually_multiplicity_sides (ha : IsCurveFamily a) (hc : IsCurveFamily c)
    (u : C(S, Circle)) {F H : Fin d → C(ℝ, ℝ)}
    (hF : ∀ k w, Circle.exp (F k w) = u (a k (Circle.exp w)))
    (hH : ∀ k w, Circle.exp (H k w) = u (c k (Circle.exp w))) (l : Fin d)
    (ha0 : ∀ k, Circle.degree (u.comp ⟨a k, ha.continuous k⟩) = 0)
    (hc0 : ∀ k, k ≠ l → Circle.degree (u.comp ⟨c k, hc.continuous k⟩) = 0)
    (hcl : Circle.degree (u.comp ⟨c l, hc.continuous l⟩) ≠ 0)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') {s s' r r' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = v)
    (hs' : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s' k))) = v')
    (hr : SymmetricProductSpace.mk (fun k => c k (Circle.exp (r k))) = v)
    (hr' : SymmetricProductSpace.mk (fun k => c k (Circle.exp (r' k))) = v')
    (heq : ∑ k, (F k (s k) - H k (r k)) = ∑ k, (F k (s' k) - H k (r' k))) {s₁ : ℝ}
    (hs₁ : c l (Circle.exp s₁) ∉ circleSet a) (hcount : crossCount s₁ (r l) (r' l) = 0) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∃ n : ℤ,
      IsClassMultiplicity (range ∘ a) (range ∘ c) (sidePoint (c l) s₁ e) φ n ∧
        IsClassMultiplicity (range ∘ a) (range ∘ c) (sidePoint (c l) s₁ (-e)) φ n := by
  obtain ⟨f, sa, ea, sb, eb, -, hf, hA, hC, hsum⟩ := exists_disc_edges ha hc φ
  choose m hm using exists_turns_of_mk_eq ha (hs.trans hA.start.symm)
  choose m' hm' using exists_turns_of_mk_eq ha (hs'.trans hA.finish.symm)
  choose n hn using exists_turns_of_mk_eq hc (hr.trans hC.finish.symm)
  choose n' hn' using exists_turns_of_mk_eq hc (hr'.trans hC.start.symm)
  -- the edge on the turning circle makes no whole turn
  have hnl : n l = n' l := by
    have h := hsum u (fun k => F k) (fun k => H k) (fun k => ⟨(F k).continuous, hF k⟩)
      fun k => ⟨(H k).continuous, hH k⟩
    simp only [hm, hm', hn, hn', Circle.lift_add_int_mul (f := u.comp ⟨a _, ha.continuous _⟩)
      (F _).continuous (hF _), Circle.lift_add_int_mul (f := u.comp ⟨c _, hc.continuous _⟩)
      (H _).continuous (hH _), ha0, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h heq
    have hsingle : ∀ q : Fin d → ℤ,
        ∑ k, (q k : ℝ) * Circle.degree (u.comp ⟨c k, hc.continuous k⟩) * (2 * π) =
          q l * Circle.degree (u.comp ⟨c l, hc.continuous l⟩) * (2 * π) := fun q =>
      Finset.sum_eq_single_of_mem l (Finset.mem_univ l) fun k _ hk => by simp [hc0 k hk]
    push_cast at h
    simp only [hsingle, zero_mul, mul_zero, Finset.sum_const_zero, add_zero] at h
    have h' : ((n l : ℝ) - n' l) * (Circle.degree (u.comp ⟨c l, hc.continuous l⟩) * (2 * π)) =
        0 := by linarith
    have h2 : (n l : ℝ) = n' l := sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right
      (mul_ne_zero (Int.cast_ne_zero.2 hcl) (by positivity)))
    exact_mod_cast h2
  have hjump : HasJump f (c l) s₁ 0 := by
    have e : crossCount s₁ (sb l) (eb l) = 0 := by
      rw [hn l, hn' l, hnl, ← crossCount_add s₁ _ (r' l) _, ← crossCount_add s₁ (r' l) (r l) _,
        DomainDetermines.crossCount_add_int_mul, crossCount_swap s₁ (r' l) (_ + _),
        DomainDetermines.crossCount_add_int_mul, crossCount_swap s₁ (r l) (r' l), hcount]
      ring
    exact e ▸ hC.jump l s₁ hs₁
  filter_upwards [Stab.eventually_sidePoint_mem_offCurves hc ha (k := l) (θ := s₁)
    (fun j h => hs₁ (mem_iUnion.2 ⟨j, h⟩)), hjump] with e ⟨h₁, h₂⟩ he
  exact ⟨f (sidePoint (c l) s₁ e),
    (hf _ (fun h => h₁ (Or.inr h)) (fun h => h₁ (Or.inl h)) _).2 rfl,
    (hf _ (fun h => h₂ (Or.inr h)) (fun h => h₂ (Or.inl h)) _).2 (sub_eq_zero.1 he)⟩

end FloerTheory.NegativeDefinite

end
