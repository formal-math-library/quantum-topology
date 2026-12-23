/-
The exact triangle of a crossing next to a small arc.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.ClassRelations
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Same
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ResolvedTriangle
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Cube

/-!
# The exact triangle of a crossing

A half twist of the ends of two small arcs side by side can be resolved in two ways.  The three
submanifolds have Floer cohomologies in an exact triangle with any other one.

## Main results

* `SeidelSmith.DottedSpace.IsTriangle.of_isSame`: isomorphic spaces.
* `SeidelSmith.dottedClass_triangle`: the triangle.
-/

open EmbeddedKahler Function Set SymplecticKhovanov

noncomputable section

namespace SeidelSmith

section Triangle

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

/-- An exact pair of maps between isomorphic spaces. -/
theorem range_conj_eq_ker {F U V W U' V' W' : Type*} [Field F] [AddCommGroup U] [Module F U]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup U'] [Module F U']
    [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W'] {f : U →ₗ[F] V} {g : V →ₗ[F] W}
    (h : LinearMap.range f = LinearMap.ker g) (u : U' ≃ₗ[F] U) (v : V' ≃ₗ[F] V) (w : W' ≃ₗ[F] W) :
    LinearMap.range (v.symm.toLinearMap ∘ₗ f ∘ₗ u.toLinearMap) =
      LinearMap.ker (w.symm.toLinearMap ∘ₗ g ∘ₗ v.toLinearMap) := by
  ext x
  have h1 := SetLike.ext_iff.1 h (v x)
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_coe, w.symm.map_eq_zero_iff, v.symm_apply_eq] at h1 ⊢
  rw [← h1]
  exact ⟨fun ⟨y, hy⟩ => ⟨u y, hy⟩, fun ⟨y, hy⟩ => ⟨u.symm y, by rwa [u.apply_symm_apply]⟩⟩

/-- Isomorphic spaces form a triangle, too. -/
theorem DottedSpace.IsTriangle.of_isSame {F : Type} [Field F] {U V W U' V' W' : DottedSpace F}
    {s : ℤ} (h : U.IsTriangle V W) (hU : U'.IsSame U s) (hV : V'.IsSame V s) (hW : W'.IsSame W s) :
    U'.IsTriangle V' W' := by
  obtain ⟨f, g, h, ⟨h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨u, hu, hu'⟩ := hU
  obtain ⟨v, hv, hv'⟩ := hV
  obtain ⟨w, hw, hw'⟩ := hW
  have su {k : ℤ} {x} (hx : x ∈ U.part (k + s)) : u.symm x ∈ U'.part k :=
    mem_part_of_apply_mem (f := u.toLinearMap) u.injective hu (by simpa using hx)
  have sv {k : ℤ} {x} (hx : x ∈ V.part (k + s)) : v.symm x ∈ V'.part k :=
    mem_part_of_apply_mem (f := v.toLinearMap) v.injective hv (by simpa using hx)
  have sw {k : ℤ} {x} (hx : x ∈ W.part (k + s)) : w.symm x ∈ W'.part k :=
    mem_part_of_apply_mem (f := w.toLinearMap) w.injective hw (by simpa using hx)
  refine ⟨v.symm.toLinearMap ∘ₗ f ∘ₗ u.toLinearMap, w.symm.toLinearMap ∘ₗ g ∘ₗ v.toLinearMap,
    u.symm.toLinearMap ∘ₗ h ∘ₗ w.toLinearMap, ⟨range_conj_eq_ker h1 u v w,
      range_conj_eq_ker h2 v w u, range_conj_eq_ker h3 w u v⟩, fun k => ⟨fun x hx => ?_,
      fun x hx => ?_, fun x hx => ?_⟩, fun p => ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact sv (by simpa [add_right_comm] using (h4 _).1 _ (hu k x hx))
  · exact sw ((h4 _).2.1 _ (hv k x hx))
  · exact su ((h4 _).2.2 _ (hw k x hx))
  · simp [hu', (h5 p).1, v.symm_apply_eq, hv']
  · simp [hv', (h5 p).2.1, w.symm_apply_eq, hw']
  · simp [hw', (h5 p).2.2, u.symm_apply_eq, hu']

end Triangle

variable {F : Type} [Field F]

/-- **The exact triangle of a crossing** of the ends of two small arcs side by side. -/
theorem dottedClass_triangle {i : ℕ} {b : Bool} {X Y : Quotient isotopy}
    (hs : sizeClass Y = sizeClass X + 2) (hi : i ≤ 2 * sizeClass X)
    (hcup : cupClass i (cupClass i X) = cupClass (i + 2) (cupClass i X)) : DottedSpace.IsTriangle
      (dottedClass F Y (cupClass (if b then i + 1 else i) (cupClass i X)))
      (dottedClass F Y (cupClass (if b then i else i + 1) (cupClass i X)))
      (dottedClass F Y (twistClass (i + 2) b (cupClass (i + 1) (cupClass i X)))) := by
  obtain ⟨n, hn, A, rfl⟩ := exists_toClass_eq X
  obtain ⟨m, hm, B, rfl⟩ := exists_toClass_eq Y
  obtain rfl : m = n + 2 := hs
  change i ≤ 2 * n at hi
  obtain ⟨C, hC⟩ := exists_isArc hn hi A
  obtain ⟨G, V, θ, r, h, H⟩ := (IsResolvedCube.zero C).exists_crossing (by omega)
    ⟨i + 1, by omega⟩ b
  obtain ⟨⟨C', hC', hC''⟩, H⟩ := H Fin.elim0
  have e0 (t : Option Bool) : Fin.snoc (α := fun _ => Option Bool) Fin.elim0 t =
      fun _ : Fin (0 + 1) => t := funext fun l => by
    obtain rfl : l = Fin.last 0 := Fin.ext (by omega)
    exact Fin.snoc_last ..
  simp only [e0] at hC'' H
  obtain ⟨T, P, hT, hP, key⟩ := h.isResolution.exists_isTriangle hm B
  choose U hU using fun i => show ∃ U, (P i).HasDots F U by
    obtain ⟨U, -, hU, -⟩ := (isSame_of_carries_one hm (carries_one T) (carries_one _) (hP i)
      (hP i)).exists_hasDots F
    exact ⟨U, hU⟩
  have h1 i := isSame_dottedClass hm (hP i) (hU i)
  rw [← (toClass_eq_iff hm).2 hT] at h1
  have h2 := (key hU).of_isSame (h1 (some fun _ => false)) (h1 (some fun _ => true)) (h1 none)
  simp only [Option.elim_some, Option.elim_none] at h2
  -- the classes
  have h3 : 1 ≤ n + 1 := by omega
  have h4 (t : Bool) := cupClass_toClass h3 (by split_ifs <;> omega) (H t)
  have h5 := twistClass_toClass hm hC''
  rw [← cupClass_toClass h3 (by simp only; omega) hC'] at h5
  rw [← h4, ← h4, ← h5, ← cupClass_toClass hn hi hC] at h2
  cases b
  · simpa [hcup] using h2
  · simpa [hcup] using h2

end SeidelSmith
