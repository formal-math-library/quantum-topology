import Canon.Lemmas.TemperleyLieb.CapSpan
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# A clasp below a diagram with an arc at the bottom

An internal clasp `P` on `m` strands, placed below a diagram with `m` bottom points two of which are
joined by an arc, gives zero. No condition on the loop value is needed: on two strands it is
invertible as soon as there is a clasp, and on more strands the diagram is a product of two
generators and itself.
-/

namespace Published2.TemperleyLieb

open CategoryTheory TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k} {m n : ℕ}

/-- If there is a clasp on two strands, then the loop value is invertible. -/
theorem isUnit_of_isInternalClasp_two {P : TL k δ 2} (hP : IsInternalClasp P) : IsUnit δ := by
  let e : Diagram 2 2 := Diagram.cupCap 0 (by norm_num)
  have hne : e ≠ Diagram.id 2 := Diagram.cupCap_ne_id _ _
  let f : Diagram 2 2 →₀ k := P
  have h1 : f (Diagram.id 2) = 1 := hP.1
  have h2 : compose δ (Finsupp.single e 1) f = 0 := hP.mul_basis hne
  have h3 : f = Finsupp.single (Diagram.id 2) 1 + Finsupp.single e (f e) := by
    ext d
    have hd : d = Diagram.id 2 ∨ d = e := by
      revert d
      decide
    rcases hd with rfl | rfl
    · simp [h1, hne]
    · simp [hne.symm]
  have h4 : e.comp (Diagram.id 2) = e ∧ e.loops (Diagram.id 2) = 0 ∧ e.comp e = e ∧ e.loops e = 1 := by
    decide
  rw [h3, map_add, compose_single_single, compose_single_single, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2,
    ← Finsupp.single_add, Finsupp.single_eq_zero] at h2
  refine IsUnit.of_mul_eq_one (-f e) ?_
  linear_combination -h2

/-- A diagram with an arc between the bottom points `i` and `i + 1` does not change when the
generators at a neighbouring place and at `i` are stacked below it. -/
theorem cupCap_compose_single {i j : ℕ} (hi : i + 1 < m) (hj : j + 1 < m) (hij : j = i + 1 ∨ i = j + 1)
    (D : Diagram m n) (hD : D.1 (Sum.inl ⟨i, Nat.lt_of_succ_lt hi⟩) = Sum.inl ⟨i + 1, hi⟩) :
    compose δ (Finsupp.single (Diagram.cupCap i hi) (1 : k))
      (compose δ (Finsupp.single (Diagram.cupCap j hj) 1) (Finsupp.single D 1)) =
        Finsupp.single D 1 := by
  obtain ⟨s1, s2⟩ := stack_stack_cupCap_of_arc D.flip.isPairing (isPairing_cupCapPartner i hi)
    (isPairing_cupCapPartner j hj) (isCupCapAt_cupCapPartner i hi) (isCupCapAt_cupCapPartner j hj) hij
    fun _ => congrArg Sum.swap hD
  have h1 : (Diagram.cupCap j hj).loops D = 0 := by
    rw [← Diagram.loops_flip, Diagram.flip_cupCap]
    exact s1
  have h2 : (Diagram.cupCap i hi).loops ((Diagram.cupCap j hj).comp D) = 0 := by
    rw [← Diagram.loops_flip, Diagram.flip_comp, Diagram.flip_cupCap, Diagram.flip_cupCap]
    exact congrArg Prod.snd s2
  have h3 : ((Diagram.cupCap i hi).comp ((Diagram.cupCap j hj).comp D)).flip = D.flip := by
    rw [Diagram.flip_comp, Diagram.flip_comp, Diagram.flip_cupCap, Diagram.flip_cupCap]
    exact Diagram.ext (congrArg Prod.fst s2)
  have h4 := congrArg Diagram.flip h3
  rw [Diagram.flip_flip, Diagram.flip_flip] at h4
  rw [compose_single_single, compose_single_single, h1, h2, h4]
  simp

/-- If a combination `f` of diagrams gives zero below every generator, then it gives zero below
every diagram with an arc between two of its bottom points; on two strands the loop value has to be
invertible. -/
theorem compose_single_eq_zero_of_kill {f : Diagram m m →₀ k} (h2 : m = 2 → IsUnit δ)
    (hkill : ∀ (i : ℕ) (hi : i + 1 < m), compose δ f (Finsupp.single (Diagram.cupCap i hi) 1) = 0)
    {D : Diagram m n} (hD : ¬ D.IsMonic) : compose δ f (Finsupp.single D 1) = 0 := by
  rw [Diagram.not_isMonic_iff] at hD
  obtain ⟨a, a', haa'⟩ := id hD
  obtain ⟨i, hi, harc⟩ := D.2.exists_inl_succ haa'
  by_cases h : ∃ j, j + 1 < m ∧ (j = i + 1 ∨ i = j + 1)
  · obtain ⟨j, hj, hij⟩ := h
    rw [← cupCap_compose_single hi hj hij D harc, ← compose_assoc, hkill, map_zero,
      LinearMap.zero_apply]
  · have hm : m = 2 := by
      by_contra hcon
      apply h
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact ⟨1, by omega, Or.inl rfl⟩
      · exact ⟨i - 1, by omega, Or.inr (by omega)⟩
    exact compose_single_eq_zero_of_bottom_arc (fun _ => h2 hm) f hkill D hD

/-- If a combination `f` of diagrams gives zero below every generator, then it gives zero below
every combination of diagrams with arcs between bottom points. -/
theorem compose_eq_zero_of_kill {f : Diagram m m →₀ k} (h2 : m = 2 → IsUnit δ)
    (hkill : ∀ (i : ℕ) (hi : i + 1 < m), compose δ f (Finsupp.single (Diagram.cupCap i hi) 1) = 0)
    {x : Diagram m n →₀ k} (hx : x ∈ capSpan k m n) : compose δ f x = 0 := by
  rw [capSpan, Finsupp.supported_eq_span_single] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    exact compose_single_eq_zero_of_kill h2 hkill hD
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- A clasp below a combination of diagrams with arcs between bottom points gives zero. -/
theorem comp_eq_zero {P : TL k δ m} (hP : IsInternalClasp P) {x : TLCat.obj k δ m ⟶ TLCat.obj k δ n}
    (hx : x ∈ capSubmodule k δ m n) : (P : TLCat.obj k δ m ⟶ TLCat.obj k δ m) ≫ x = 0 :=
  compose_eq_zero_of_kill (fun h => by subst h; exact isUnit_of_isInternalClasp_two hP)
    (fun i hi => TL.basis_mul_clasp hP.1 (fun _ h => hP.mul_basis h) (Diagram.cupCap_ne_id i hi))
    ((mem_capSubmodule_iff x).1 hx)

/-- A clasp below a combination of diagrams changes it by diagrams with arcs between bottom
points. -/
theorem comp_sub_mem {P : TL k δ m} (hP : IsInternalClasp P)
    (x : TLCat.obj k δ m ⟶ TLCat.obj k δ n) :
    (P : TLCat.obj k δ m ⟶ TLCat.obj k δ m) ≫ x - x ∈ capSubmodule k δ m n :=
  (mem_capSubmodule_iff _).2 (compose_sub_mem_capSpan δ hP.1 x)

end Published2.TemperleyLieb
