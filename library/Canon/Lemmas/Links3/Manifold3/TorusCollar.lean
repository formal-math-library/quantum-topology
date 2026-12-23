/-
The collars of the tori of a splitting of a 3-manifold.
-/
import Canon.Published3.Manifold3.TorusSplitting
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Collars of the tori of a splitting

In a 3-manifold that is split along tori, every point lies in the collar of height `1` of a torus or
comes from a point of a piece that is outside the collars.

## Main results

* `Published3.TorusEndedManifold.TorusSplitting.exists_isLow`: this alternative.
* `Published3.TorusEndedManifold.TorusSplitting.mfderiv_line_true`: the lines over a torus run in
  opposite directions on the two sides.
-/

open Set Manifold
open scoped ContDiff

namespace Published3.TorusEndedManifold

universe u v w x y

variable {κ : Type v} {β : Type x} {ι : β → Type w} {M : TorusEndedManifold.{u} κ} {σ : Type y}
  {Q : ∀ b, TorusEndedManifold.{u} (ι b)}

theorem unionEnd_eq_unionEnd {e e' : Σ b, ι b} {p p' : (Circle × Circle) × ℝ}
    (h : unionEnd Q e p = unionEnd Q e' p') : e = e' ∧ p = p' := by
  obtain ⟨b, i⟩ := e
  obtain ⟨b', i'⟩ := e'
  obtain ⟨h1, h2⟩ := Sigma.ext_iff.1 h
  obtain rfl : b = b' := h1
  obtain ⟨rfl, rfl⟩ := (Q b).injective_torusEnd i i' p p' (eq_of_heq h2)
  exact ⟨rfl, rfl⟩

theorem isClosed_image_torusEnd_Ici (k : κ) {c : ℝ} (hc : c ≤ 0) :
    IsClosed (M.torusEnd k '' {p | c ≤ p.2}) := by
  have h : {p : (Circle × Circle) × ℝ | c ≤ p.2} = {p | 0 ≤ p.2} ∪ univ ×ˢ Icc c 0 := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_prod, mem_univ, mem_Icc, true_and]
    constructor
    · intro h
      rcases le_total 0 p.2 with h0 | h0
      exacts [.inl h0, .inr ⟨h, h0⟩]
    · rintro (h | h)
      exacts [hc.trans h, h.1]
  rw [h, image_union]
  exact (M.isClosed_image_torusEnd k).union ((isCompact_univ.prod isCompact_Icc).image
    (M.isLocalDiffeomorph_torusEnd k).contMDiff.continuous).isClosed

namespace TorusSplitting

variable (S : TorusSplitting M σ Q)

/-- A side of a torus of the splitting. -/
abbrev sideEnd (s : σ) (ε : Bool) (p : (Circle × Circle) × ℝ) : Σ b, (Q b).carrier :=
  unionEnd Q (S.side (.inl (s, ε))) p

theorem incl_sideEnd (s : σ) (q : Circle × Circle) (t : ℝ) :
    S.incl (S.sideEnd s true (S.gluing s q, -t)) = S.incl (S.sideEnd s false (q, t)) :=
  (S.incl_eq_incl_iff _ _).2 (.inr ⟨s, q, t, Sym2.eq_swap⟩)

theorem exists_incl_sideEnd_not (s : σ) (ε : Bool) (p : (Circle × Circle) × ℝ) :
    ∃ q, S.incl (S.sideEnd s (!ε) (q, -p.2)) = S.incl (S.sideEnd s ε p) := by
  obtain ⟨q, t⟩ := p
  cases ε
  · exact ⟨_, S.incl_sideEnd s q t⟩
  · refine ⟨(S.gluing s).symm q, ?_⟩
    have h := S.incl_sideEnd s ((S.gluing s).symm q) (-t)
    rw [Diffeomorph.apply_symm_apply, neg_neg] at h
    exact h.symm

theorem sideEnd_eq_sideEnd {s s' : σ} {ε ε' : Bool} {p p' : (Circle × Circle) × ℝ}
    (h : S.sideEnd s ε p = S.sideEnd s' ε' p') : s = s' ∧ ε = ε' ∧ p = p' := by
  obtain ⟨h1, h2⟩ := unionEnd_eq_unionEnd h
  have h3 := Sum.inl.inj (S.side.injective h1)
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3, h2⟩

/-- The point of a piece is not beyond the height `-1` over a torus. -/
def IsLow (x : Σ b, (Q b).carrier) : Prop := ∀ s ε p, S.sideEnd s ε p = x → p.2 ≤ -1

theorem isLow_sideEnd {s : σ} {ε : Bool} {p : (Circle × Circle) × ℝ} (h : p.2 ≤ -1) :
    S.IsLow (S.sideEnd s ε p) := fun s' ε' p' h' => by
  obtain ⟨-, -, rfl⟩ := S.sideEnd_eq_sideEnd h'
  exact h

theorem exists_isLow (y : M.carrier) : (∃ s p, |p.2| < 1 ∧ S.incl (S.sideEnd s false p) = y) ∨
    ∃ x, S.IsLow x ∧ S.incl x = y := by
  obtain ⟨x, rfl⟩ := S.surjective_incl y
  by_cases h : S.IsLow x
  · exact .inr ⟨x, h, rfl⟩
  simp only [IsLow, not_forall, not_le] at h
  obtain ⟨s, ε, p, rfl, hp⟩ := h
  obtain ⟨q, hq⟩ := S.exists_incl_sideEnd_not s ε p
  by_cases h1 : 1 ≤ p.2
  · exact .inr ⟨_, S.isLow_sideEnd (by simpa using h1), hq⟩
  · refine .inl ?_
    cases ε
    · exact ⟨s, p, abs_lt.2 ⟨hp, not_le.1 h1⟩, rfl⟩
    · exact ⟨s, _, (abs_neg p.2).trans_lt (abs_lt.2 ⟨hp, not_le.1 h1⟩), hq⟩

/-- Two low points with one image are equal. -/
theorem IsLow.eq {x x' : Σ b, (Q b).carrier} (hx : S.IsLow x) (hx' : S.IsLow x')
    (h : S.incl x = S.incl x') : x = x' := by
  rcases (S.incl_eq_incl_iff _ _).1 h with h | ⟨s, q, t, h⟩
  · exact h
  exfalso
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := hx s false _ rfl
    have h2 := hx' s true _ rfl
    simp only at h1 h2
    linarith
  · have h1 := hx s true _ rfl
    have h2 := hx' s false _ rfl
    simp only at h1 h2
    linarith

/-- The image of a low point lies outside the open collars. -/
theorem IsLow.one_le_abs {x : Σ b, (Q b).carrier} (hx : S.IsLow x) {s : σ}
    {p : (Circle × Circle) × ℝ} (h : S.incl (S.sideEnd s false p) = S.incl x) : 1 ≤ |p.2| := by
  rcases (S.incl_eq_incl_iff _ _).1 h with rfl | ⟨s', q, t, h⟩
  · exact le_abs.2 (.inr (le_neg_of_le_neg (hx s false p rfl)))
  · rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, -⟩
    · obtain ⟨-, -, rfl⟩ := S.sideEnd_eq_sideEnd h1
      exact le_abs.2 (.inl (neg_le_neg_iff.1 (hx s' true _ rfl)))
    · simpa using (S.sideEnd_eq_sideEnd h1).2.1

theorem incl_sideEnd_false_eq {s s' : σ} {p p' : (Circle × Circle) × ℝ}
    (h : S.incl (S.sideEnd s false p) = S.incl (S.sideEnd s' false p')) : s = s' ∧ p = p' := by
  rcases (S.incl_eq_incl_iff _ _).1 h with h | ⟨s, q, t, h⟩
  · obtain ⟨h1, -, h2⟩ := S.sideEnd_eq_sideEnd h
    exact ⟨h1, h2⟩
  · rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩ <;> simpa using (S.sideEnd_eq_sideEnd h).2.1

theorem hasMFDerivAt_line (e : Σ b, ι b) (q : Circle × Circle) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (unionEnd Q e (q, t))) t
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (unionEnd Q e (q, t))) t) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => S.incl (unionEnd Q e (q, t)) :=
    (S.isLocalDiffeomorph_incl e.1).contMDiff.comp
      (((Q e.1).isLocalDiffeomorph_torusEnd e.2).contMDiff.comp
        (contMDiff_const.prodMk contMDiff_id))
  exact (h.mdifferentiableAt (by simp)).hasMFDerivAt

/-- On the two sides of a torus the lines over it run in opposite directions. -/
theorem mfderiv_line_true (s : σ) (q : Circle × Circle) (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (S.sideEnd s true (S.gluing s q, t))) (-t) (1 : ℝ) :
      EuclideanSpace ℝ (Fin 3)) =
        -mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (S.sideEnd s false (q, t))) t (1 : ℝ) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ => -r) (-t) _ :=
    (hasFDerivAt_id (-t)).neg.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (S.sideEnd s false (q, t))) (-(-t))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (S.sideEnd s false (q, t))) t) := by
    rw [neg_neg]
    exact S.hasMFDerivAt_line _ q t
  have h3 := HasMFDerivAt.comp (-t) h2 h1
  have h4 : (fun t => S.incl (S.sideEnd s false (q, t))) ∘ (fun r : ℝ => -r) =
      fun r => S.incl (S.sideEnd s true (S.gluing s q, r)) := funext fun r => by
    have h5 := S.incl_sideEnd s q (-r)
    rw [neg_neg] at h5
    exact h5.symm
  rw [h4] at h3
  refine (congrArg (fun L => L (1 : ℝ)) h3.mfderiv).trans ?_
  exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => S.incl (S.sideEnd s false (q, t))) t) (1 : ℝ)

end TorusSplitting

end Published3.TorusEndedManifold
