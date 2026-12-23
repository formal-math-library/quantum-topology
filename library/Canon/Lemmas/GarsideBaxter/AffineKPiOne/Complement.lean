import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization
import Canon.Lemmas.GarsideBaxter.Artin.Interval
import Canon.Lemmas.GarsideBaxter.Artin.Parabolic
import Canon.Lemmas.GarsideBaxter.NonCrossing.Parabolic

/-!
# The maximal parabolic parts of the interval below a Coxeter element

For an ordering `l` of the indices with product `c` and an index `s`, removing `s` from `l` gives
an element `c_s` of the interval with `c = t_s c_s`, where `t_s` is the reflection in the projective
root of `s`. An element `u` of the interval is below `c_s` exactly when `t_s` is below the left
complement `c u⁻¹`.

* `GarsideBaxter.windowReflection`: the reflection `t_s`.
* `GarsideBaxter.le_wordProd_erase_iff`: being below `c_s` as a condition on the left complement.
* `GarsideBaxter.reflectionLength_restrictHom_le`: subsystems do not increase the length.
-/

namespace GarsideBaxter

open CoxeterSystem Module Submodule

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W}

/-- For a reflection `t` below `w`, an element of `[1, w]` is below `t w` exactly when `t` is
below its left complement. -/
theorem le_reflection_mul_iff {w t u : W} (ht : IsReflectionBelow cs w t)
    (hu : u ∈ reflectionInterval cs w) :
    reflectionLength cs u + reflectionLength cs (u⁻¹ * (t * w)) = reflectionLength cs (t * w) ↔
      IsReflectionBelow cs (w * u⁻¹) t := by
  have h1 : reflectionLength cs (u⁻¹ * (t * w)) = reflectionLength cs (t * (w * u⁻¹)) := by
    rw [← reflectionLength_conj cs u (u⁻¹ * (t * w)), mul_inv_cancel_left, mul_assoc]
  have h2 : reflectionLength cs (w * u⁻¹) = reflectionLength cs (u⁻¹ * w) := by
    rw [← reflectionLength_conj cs u (u⁻¹ * w), mul_inv_cancel_left]
  have h3 := ht.length_mul
  rw [mem_reflectionInterval] at hu
  rw [h1]
  exact ⟨fun h => ⟨ht.isReflection, by omega⟩, fun h => by have := h.length_mul; omega⟩

/-- The reflection length of the value of a word is at most its length. -/
theorem reflectionLength_wordProd_le (ω : List B) :
    reflectionLength cs (cs.wordProd ω) ≤ ω.length := by
  rw [wordProd, ← List.length_map (f := cs.simple) (as := ω)]
  refine reflectionLength_prod_le cs fun t ht => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ht
  exact cs.isReflection_simple i

variable (M) [Fintype B] [DecidableEq B]

/-- The reflection in the projective root of `s`: the left complement of the product of the
other letters. -/
noncomputable def windowReflection (l : List B) (s : B) : M.Group :=
  reflectionOf M (projectiveRoot M l s)

/-- It is a reflection. -/
theorem isReflection_windowReflection (l : List B) (s : B) :
    M.toCoxeterSystem.IsReflection (windowReflection M l s) :=
  isReflection_reflectionOf (isRoot_projectiveRoot M l s)

variable {M} {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)

include hmem in
/-- The word without `s` is the Coxeter element times the reflection `t_s`. -/
theorem windowReflection_mul_wordProd (s : B) :
    windowReflection M l s * M.toCoxeterSystem.wordProd l =
      M.toCoxeterSystem.wordProd (l.erase s) := by
  obtain ⟨a, b, ha, hab, he⟩ := List.exists_erase_eq (hmem s)
  have hidx : l.idxOf s = a.length := by
    rw [hab, List.idxOf_append, if_neg ha, List.idxOf_cons_self, zero_add]
  have ht : windowReflection M l s = M.toCoxeterSystem.wordProd a * M.simple s *
      (M.toCoxeterSystem.wordProd a)⁻¹ := by
    rw [windowReflection, projectiveRoot, hidx, hab, List.take_left,
      reflectionOf_titsRepresentation (isRoot_single M s), reflectionOf_single]
  rw [ht, he, hab, wordProd_append, wordProd_append, wordProd_cons,
    ← M.toCoxeterSystem_simple]
  simp only [mul_assoc, inv_mul_cancel_left, M.toCoxeterSystem.simple_mul_simple_cancel_left]

variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)

include hl hmem hker in
/-- The product of all letters but one has reflection length one less than the Coxeter
element. -/
theorem reflectionLength_wordProd_erase (s : B) :
    reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.wordProd (l.erase s)) + 1 =
      Fintype.card B := by
  have hle : reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.wordProd (l.erase s)) ≤
      (l.erase s).length := reflectionLength_wordProd_le _
  have hge := reflectionLength_le_reflection_mul (isReflection_windowReflection M l s)
    (M.toCoxeterSystem.wordProd l)
  rw [windowReflection_mul_wordProd hmem, reflectionLength_coxeter hl hmem hker] at hge
  rw [List.length_erase_of_mem (hmem s), length_eq_card hl hmem] at hle
  have : 0 < Fintype.card B := Fintype.card_pos_iff.2 ⟨s⟩
  omega

include hl hmem hker in
/-- The reflection `t_s` is below the Coxeter element. -/
theorem isReflectionBelow_windowReflection (s : B) :
    IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)
      (windowReflection M l s) :=
  ⟨isReflection_windowReflection M l s, by
    rw [windowReflection_mul_wordProd hmem, reflectionLength_wordProd_erase hl hmem hker,
      reflectionLength_coxeter hl hmem hker]⟩

include hl hmem hker in
/-- An element of the interval is below the product of the letters other than `s` exactly when
`t_s` is below its left complement. -/
theorem le_wordProd_erase_iff {u : M.Group}
    (hu : u ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l)) (s : B) :
    reflectionLength M.toCoxeterSystem u +
        reflectionLength M.toCoxeterSystem (u⁻¹ * M.toCoxeterSystem.wordProd (l.erase s)) =
      reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.wordProd (l.erase s)) ↔
      IsReflectionBelow M.toCoxeterSystem (M.toCoxeterSystem.wordProd l * u⁻¹)
        (windowReflection M l s) := by
  rw [← windowReflection_mul_wordProd hmem s]
  exact le_reflection_mul_iff (isReflectionBelow_windowReflection hl hmem hker s) hu

/-- The embedding of a subsystem does not increase the reflection length. -/
theorem reflectionLength_restrictHom_le (T : Set B) [Fintype T] [DecidableEq T]
    (x : (M.restrict T).Group) :
    reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.restrictHom T x) ≤
      reflectionLength (M.restrict T).toCoxeterSystem x := by
  obtain ⟨ts, hlen, hts, rfl⟩ := exists_minimal_reflection_word (M.restrict T).toCoxeterSystem x
  rw [map_list_prod, ← hlen, ← List.length_map (f := M.toCoxeterSystem.restrictHom T) (as := ts)]
  refine reflectionLength_prod_le _ fun t ht => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
  exact (isReflection_restrictHom_iff M T).2 (hts r hr)

end GarsideBaxter
