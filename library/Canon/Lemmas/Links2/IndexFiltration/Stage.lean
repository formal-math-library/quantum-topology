import Canon.Lemmas.Links2.IndexFiltration.Room
import Canon.Published2.IndexFiltration.Stage

/-!
# Framed functions on tuples of bordisms

The framed functions on a tuple of bordisms are those of the family of manifolds in `ℝ^r × ℝ^(d+1)`
that the bordisms form, for each choice of `r`.
-/

open CobordismProgram.LongManifold HigherBord

namespace Published2.IndexFiltration.TypicalTuple

open FramedFunction

variable {r n d l m : ℕ} {k : ℤ} {K : Fin (d + 1) → ℕ}

/-- A framed function is given by its values on the bordisms. -/
theorem ext_of_eqOn {p q : TypicalTuple n d k m K l} (h : p.bordisms = q.bordisms)
    (hf : Set.EqOn p.f q.f (total p.bordisms)) (hv : Set.EqOn p.v q.v (total p.bordisms)) :
    p = q := by
  have h1 {β : Type} [Zero β] {f g : TotalInf (d + 1) l → β} (hfg : Set.EqOn f g (total p.bordisms))
      (hf : Function.support f ⊆ total p.bordisms) (hg : Function.support g ⊆ total q.bordisms) :
      f = g :=
    (Set.indicator_eq_self.2 hf).symm.trans
      ((Set.indicator_congr hfg).trans (Set.indicator_eq_self.2 (h ▸ hg)))
  exact TypicalTuple.ext h (h1 hf p.support_f q.support_f) (h1 hv p.support_v q.support_v)

variable {M : Set (Total r (d + 1) l)}

/-- The vectors of a tuple, in each room for the bordisms. -/
theorem exists_family (p : TypicalTuple n d k m K l) (hM : Total.toInf '' M = total p.bordisms)
    (hM' : IsSubmersed n M) : ∃ w : Total r (d + 1) l → ℕ → (Fin r → ℝ) × (Fin (d + 1) → ℝ),
      (∀ x ∈ M, ∀ i, p.v x.toInf i = (extendZero r (w x i).1, (w x i).2)) ∧
        IsTypicalFamily n k M (p.f ∘ Total.toInf) w := by
  obtain ⟨r', M', w, hM1, hw, h⟩ := p.isTypicalFamily
  let w' (x : Total r (d + 1) l) (i : ℕ) : (Fin r → ℝ) × (Fin (d + 1) → ℝ) :=
    (fun j => (p.v x.toInf i).1 j, (p.v x.toInf i).2)
  have h1 (x' : Total r' (d + 1) l) (hx' : x' ∈ M') (x : Total r (d + 1) l)
      (h : x'.toInf = x.toInf) (i : ℕ) : w' x i = room r' r (d + 1) (w x' i) := by
    simp only [w', ← h, hw x' hx']
    exact Prod.ext (funext fun j => (room_fst _ j).symm) rfl
  refine ⟨w', fun x hx i => ?_,
    h.room (hM1.trans hM.symm) hM' fun x' hx' x _ hxx' i => h1 x' hx' x hxx' i⟩
  obtain ⟨x', hx', hxx'⟩ := (hM.trans hM1.symm).subset ⟨x, hx, rfl⟩
  rw [h1 x' hx' x hxx', extendZero_room (h.room_room (hM1.trans hM.symm).subset hx' i), ← hxx',
    hw x' hx']
  rfl

/-- A framed function on a tuple of bordisms may be given in some room. -/
theorem exists_of_family (p : StablePBordTuple n (d + 1) m K l) (hM : Total.toInf '' M = total p)
    {f : Total r (d + 1) l → ℝ} {w : Total r (d + 1) l → ℕ → (Fin r → ℝ) × (Fin (d + 1) → ℝ)}
    (h : IsTypicalFamily n k M f w)
    (eq_last : ∀ x ∈ M, ∀ i j, (p.1.1 i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (p.1.1 i).b j x.2.2 →
      f x = x.2.1 (Fin.last d))
    (lt_a : ∀ x ∈ M, ∀ j, x.2.1 (Fin.last d) < (p.1.1 (Fin.last d)).a j x.2.2 →
      f x < (p.1.1 (Fin.last d)).a j x.2.2)
    (b_lt : ∀ x ∈ M, ∀ j, (p.1.1 (Fin.last d)).b j x.2.2 < x.2.1 (Fin.last d) →
      (p.1.1 (Fin.last d)).b j x.2.2 < f x) :
    ∃ q : TypicalTuple n d k m K l, q.bordisms = p ∧ (∀ x ∈ M, q.f x.toInf = f x) ∧
      ∀ x ∈ M, ∀ i, q.v x.toInf i = (extendZero r (w x i).1, (w x i).2) := by
  have key {P : TotalInf (d + 1) l → Prop} (h : ∀ x ∈ M, P x.toInf) : ∀ x ∈ total p, P x := by
    rw [← hM]
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx
  obtain ⟨F, V, hF, hV, hF0, hV0, hFV⟩ := exists_extension h
  exact ⟨{ bordisms := p
           f := F
           v := V
           support_f := hM ▸ hF0
           support_v := hM ▸ hV0
           isTypicalFamily := ⟨r, M, w, hM, hV, hFV⟩
           eq_last := key fun x hx i j h1 h2 => (hF x hx).trans (eq_last x hx i j h1 h2)
           lt_a := key fun x hx j h1 => (hF x hx).trans_lt (lt_a x hx j h1)
           b_lt := key fun x hx j h1 => (b_lt x hx j h1).trans_eq (hF x hx).symm }, rfl, hF, hV⟩

end Published2.IndexFiltration.TypicalTuple
