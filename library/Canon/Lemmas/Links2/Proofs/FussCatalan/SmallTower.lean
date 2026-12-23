/-
Jones towers in the smallest universe that holds the larger factor.
-/
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.Subfactor.JonesTowerStructure
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.RingTheory.Finiteness.Small

/-!
# Small Jones towers

An inclusion of factors of type II₁ with a Jones tower has one in every universe that holds a copy
of the larger factor.

## Main results

* `Published2.Links.FussCatalan.exists_isJonesTower_small`
* `Published2.Links.FussCatalan.small_of_isJonesTower`
-/

namespace Published2.Links.FussCatalan

open Subfactor

universe u v w

/-- A small star-algebra has a copy in the lower universe. -/
theorem exists_starAlgEquiv_small (A : Type u) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Small.{v} A] :
    ∃ (A' : Type v) (_ : Ring A') (_ : StarRing A') (_ : Algebra ℂ A') (_ : StarModule ℂ A'),
      Nonempty (A' ≃⋆ₐ[ℂ] A) := by
  let f : Shrink.{v} A ≃ₐ[ℂ] A := Shrink.algEquiv ℂ A
  let s : StarRing (Shrink.{v} A) :=
    { star := fun x => f.symm (star (f x))
      star_involutive := fun x => by simp
      star_mul := fun x y => by simp
      star_add := fun x y => by simp }
  have hs : ∀ x : Shrink.{v} A, f (star x) = star (f x) := fun x => f.apply_symm_apply _
  exact ⟨Shrink.{v} A, inferInstance, s, inferInstance,
    ⟨fun c x => f.injective (by rw [hs, map_smul, star_smul, map_smul, hs])⟩,
    ⟨StarAlgEquiv.ofAlgEquiv f hs⟩⟩

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The levels of a Jones tower are as small as the second one. -/
theorem small_level (h : IsAlgebraicJonesTower T e tr) [Small.{v} (T 1)] (k : ℕ) :
    Small.{v} (T k) := by
  suffices hk : ∀ k, Small.{v} (T (k + 1)) by
    rcases k with _ | k
    exacts [small_subset (h.mono 0), hk k]
  intro k
  induction k with
  | zero => assumption
  | succ k ih =>
    have hz : Small.{v} {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y} := by
      refine small_subset (s := Set.range fun p : T (k + 1) × T (k + 1) =>
        (p.1 : B) * e (k + 1) * p.2) ?_
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    have := Submodule.small_span.{v} (R := ℂ)
      {z : B | ∃ x ∈ T (k + 1), ∃ y ∈ T (k + 1), z = x * e (k + 1) * y}
    rw [h.2.2.2.2.2.2.2.1 k] at this
    exact this

/-- A Jones tower restricts to every star-algebra that holds its levels. -/
theorem isAlgebraicJonesTower_comap (h : IsAlgebraicJonesTower T e tr) {A : Type v} [Ring A]
    [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (j : A →⋆ₐ[ℂ] B) (hj : Function.Injective j)
    (hT : ∀ k, ∀ x ∈ T k, ∃ y, j y = x) {e' : ℕ → A} (he : ∀ k, j (e' k) = e k) :
    IsAlgebraicJonesTower (fun k => (T k).comap j) e' (tr.comp j.toAlgHom.toLinearMap) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun k x hx => h1 k hx, ?_, fun k x hx y hy => ?_, fun k x hx hne => ?_, ?_, fun k => ?_,
    fun k x hx => ?_, fun k => ?_, fun k x hx => ?_⟩
  · rw [LinearMap.comp_apply]
    exact (congrArg tr (map_one j)).trans h2
  · simpa using h3 k (j x) hx (j y) hy
  · have h := h4 k (j x) hx ((map_ne_zero_iff j hj).2 hne)
    rwa [← map_star, ← map_mul] at h
  · exact hj (by rw [he, h5, map_zero])
  · exact ⟨hj (by rw [map_mul, he]; exact (h6 k).1), hj (by rw [map_star, he]; exact (h6 k).2)⟩
  · obtain ⟨y, hy, hy1, hy2⟩ := h7 k (j x) hx
    obtain ⟨y, rfl⟩ := hT k y hy
    exact ⟨y, hy, fun z hz => by simpa using hy1 (j z) hz, hj (by simpa [he] using hy2)⟩
  · refine Submodule.map_injective_of_injective (f := j.toAlgHom.toLinearMap) hj ?_
    rw [Submodule.map_span]
    refine (congrArg (Submodule.span ℂ) (Set.ext fun z => ⟨?_, ?_⟩)).trans
      ((h8 k).trans (SetLike.ext fun z => ⟨fun hz => ?_, ?_⟩))
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨j x, hx, j y, hy, by simp [he]⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := hT _ x hx
      obtain ⟨y, rfl⟩ := hT _ y hy
      exact ⟨_, ⟨x, hx, y, hy, rfl⟩, by simp [he]⟩
    · obtain ⟨z, rfl⟩ := hT _ z hz
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact hz
  · simpa [he] using h9 k (j x) hx

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- An algebra that holds a Jones tower of an inclusion holds a copy of the larger factor. -/
theorem small_of_isJonesTower (hJ : IsJonesTower N M T e tr) : Small.{u} M.toStarSubalgebra := by
  obtain ⟨ι, -⟩ := hJ.exists_equiv
  exact small_map ι.toEquiv

/-- An inclusion with a Jones tower has one in every universe that holds the larger factor. -/
theorem exists_isJonesTower_small (hJ : IsJonesTower N M T e tr) [Small.{v} M.toStarSubalgebra] :
    ∃ (A : Type v) (_ : Ring A) (_ : StarRing A) (_ : Algebra ℂ A) (_ : StarModule ℂ A)
      (T' : ℕ → StarSubalgebra ℂ A) (e' : ℕ → A) (tr' : A →ₗ[ℂ] ℂ), IsJonesTower N M T' e' tr' := by
  have h := hJ.isAlgebraic
  obtain ⟨ι, hι, hιtr⟩ := hJ.exists_equiv
  have : Small.{v} (T 1) := small_map ι.symm.toEquiv
  have := fun k => small_level.{u, v} h k
  have : Small.{v} (⨆ k, T k : StarSubalgebra ℂ B) := by
    refine small_subset (s := ⋃ k, (T k : Set B)) fun x hx => ?_
    exact Set.mem_iUnion.2 (h.mem_iSup_iff.1 hx)
  obtain ⟨A, _, _, _, _, ⟨E⟩⟩ := exists_starAlgEquiv_small.{u, v} (⨆ k, T k : StarSubalgebra ℂ B)
  let j : A →⋆ₐ[ℂ] B := (StarSubalgebra.subtype _).comp
    (E : A →⋆ₐ[ℂ] (⨆ k, T k : StarSubalgebra ℂ B))
  have hj : Function.Injective j := Subtype.val_injective.comp E.injective
  have hT : ∀ k, ∀ x ∈ T k, ∃ y, j y = x := fun k x hx =>
    ⟨E.symm ⟨x, le_iSup T k hx⟩, congrArg Subtype.val (E.apply_symm_apply _)⟩
  have he : ∀ k, ∃ y, j y = e k := fun k => by
    rcases k with _ | k
    exacts [⟨0, by rw [h.e_zero, map_zero]⟩, hT _ _ (h.e_mem k)]
  choose e' he' using he
  refine ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, _, e', _,
    isJonesTower_of_isAlgebraicJonesTower hJ.isIIOneFactor_fst hJ.isIIOneFactor_snd hJ.le
      hJ.index_ne_top (isAlgebraicJonesTower_comap h j hj hT he') ?_⟩
  let g : (T 1).comap j →⋆ₐ[ℂ] T 1 :=
    (j.comp (StarSubalgebra.subtype _)).codRestrict (T 1) fun x => x.2
  have hg : Function.Bijective g :=
    ⟨fun x y hxy => Subtype.ext (hj (show (g x : B) = g y by rw [hxy])), fun x => by
      obtain ⟨y, hy⟩ := hT 1 x x.2
      exact ⟨⟨y, show j y ∈ T 1 from hy ▸ x.2⟩, Subtype.ext hy⟩⟩
  have hι' : ∀ x, j (((StarAlgEquiv.ofBijective g hg).symm (ι x) : (T 1).comap j) : A) = ι x :=
    fun x => congrArg Subtype.val ((StarAlgEquiv.ofBijective g hg).apply_symm_apply (ι x))
  refine ⟨ι.trans (StarAlgEquiv.ofBijective g hg).symm, fun x => ?_, fun τ hτ x => ?_⟩
  · rw [← hι x, ← hι' x]
    rfl
  · rw [← hιtr τ hτ x, ← hι' x]
    rfl

end Published2.Links.FussCatalan
