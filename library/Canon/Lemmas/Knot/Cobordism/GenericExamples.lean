/-
Generic link cobordisms and changes of time: examples.
-/
import Canon.Lemmas.Knot.Cobordism.TimeChange
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Knot.Cobordism.TranslationTrack
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.Translate

/-!
# Examples of generic link cobordisms

* A translate of a link in general position is in general position
  (`Diagram.exists_isProjectionOf_translate`); hence the sheared cylinder over such a link is a
  generic link cobordism (`Knot.isGeneric_shearedCylinder`).  It is not a change of time of the
  product cobordism (`Knot.not_isTimeChange_cylinder_shearedCylinder`), to which it is isotopic.
* The empty link cobordism is generic (`Knot.isGeneric_emptyCobordism`).
* The torus `Knot.torusCobordism` is not generic (`Knot.not_isGeneric_torusCobordism`): at the
  times strictly between `1 / 4` and `3 / 4` its slice is a pair of circles, one above the other.
* A change of time carries the slices of a link cobordism to the slices of the other one, in the
  same order (`Knot.LinkCobordism.IsTimeChange.exists_strictMono`).
-/

open scoped Manifold ContDiff Topology

namespace Diagram

/-- A translate of a link of `ℝ³` in general position is in general position. -/
theorem exists_isProjectionOf_translate {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : ∃ D : PlaneDiagram n, D.IsProjectionOf L) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf (L.translate v) := by
  obtain ⟨a, b, c₃⟩ := (exists_isProjectionOf_iff L (fun i t => vertProj (L i t))
    fun _ _ => rfl).1 h
  have hd : ∀ i t, deriv (fun t => vertProj (L i t) + vertProj v) t =
      deriv (fun t => vertProj (L i t)) t := fun i t => deriv_add_const _
  refine (exists_isProjectionOf_iff (L.translate v) (fun i t => vertProj (L i t) + vertProj v)
    fun i t => ?_).2 ⟨fun i t => ?_, fun i j s t heq hne => ?_, fun i j k s t u h1 h2 => ?_⟩
  · show vertProj (L i t + v) = vertProj (L i t) + vertProj v
    rw [← vertProjL_apply, map_add]
    rfl
  · rw [hd]
    exact a i t
  · rw [hd, hd]
    exact b i j s t (add_right_cancel heq) hne
  · exact c₃ i j k s t u (add_right_cancel h1) (add_right_cancel h2)

end Diagram

namespace Knot

open Diagram

variable {n : ℕ}

/-- The slice of the sheared cylinder over `L` at the height `t` is the translate of `L` by
`shearBump t • e`. -/
theorem mem_shearedCylinder_carrier
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (e x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (x, t) ∈ (shearedCylinder L e).carrier ↔ x - shearBump t • e ∈ L.carrier := by
  constructor
  · rintro ⟨p, hp, hpx⟩
    have h2 : p.2 = t := congrArg Prod.snd hpx
    have h1 : p.1 + (1 * shearBump p.2) • e = x := congrArg Prod.fst hpx
    rw [← h1, h2, one_mul, add_sub_cancel_right]
    exact hp
  · intro hx
    refine ⟨(x - shearBump t • e, t), hx, ?_⟩
    rw [shearDiffeo_apply, one_mul, sub_add_cancel]

/-- The sheared cylinder over a link in general position is a generic link cobordism: all its
slices are translates of the link. -/
theorem isGeneric_shearedCylinder
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : ∃ D : PlaneDiagram n, D.IsProjectionOf L) (e : EuclideanSpace ℝ (Fin 3)) :
    (shearedCylinder L e).IsGeneric := by
  refine Set.finite_empty.subset ?_
  rintro t ⟨-, hbad⟩
  obtain ⟨D, hD⟩ := exists_isProjectionOf_translate h (shearBump t • e)
  refine hbad ⟨n, L.translate (shearBump t • e), D, hD, ?_⟩
  ext x
  rw [L.mem_carrier_translate]
  exact (mem_shearedCylinder_carrier L e x t).symm

/-- The empty link cobordism is generic: all its slices are the empty link. -/
theorem isGeneric_emptyCobordism : emptyCobordism.IsGeneric := by
  refine Set.finite_empty.subset ?_
  rintro t ⟨-, hbad⟩
  obtain ⟨D, hD⟩ := (exists_isProjectionOf_iff (n := 0) (unlink 0) (fun i => i.elim0)
    (fun i => i.elim0)).2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine hbad ⟨0, unlink 0, D, hD, ?_⟩
  ext x
  exact ⟨fun hx => (notMem_carrier_of_fin_zero _ x hx).elim, fun hx => hx.elim⟩

/-- A link whose points lie on the unit cylinder around the vertical axis, and which has two
points one above the other, is not in general position: its shadow has a tangency there. -/
theorem not_isProjectionOf_of_forall_sq_add_sq_eq_one
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {D : PlaneDiagram n}
    (hD : D.IsProjectionOf L) (hcirc : ∀ i s, L i s 0 ^ 2 + L i s 1 ^ 2 = 1)
    {i j : Fin n} {s t : ℝ} (h0 : L i s 0 = L j t 0) (h1 : L i s 1 = L j t 1)
    (h2 : L i s 2 ≠ L j t 2) : False := by
  have hDi : ∀ i u, D i u 0 = L i u 0 ∧ D i u 1 = L i u 1 := fun i u => by
    rw [hD.1 i u]
    simp [vertProj]
  have heq : D i s = D j t := by
    ext k
    fin_cases k
    · exact ((hDi i s).1.trans h0).trans (hDi j t).1.symm
    · exact ((hDi i s).2.trans h1).trans (hDi j t).2.symm
  have hne : ¬ SameParam i j s t := by
    rintro ⟨rfl, k, hk⟩
    have hper : L i s = L i t := by
      have hs : s = t + k * (2 * Real.pi) := by linarith
      rw [hs]
      exact (L.periodic i).int_mul k t
    exact h2 (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hper)
  have hdet := D.planeDet_deriv_ne_zero heq hne
  -- the velocity of each branch is orthogonal to the radius
  have hort : ∀ i u, D i u 0 * deriv (D i) u 0 + D i u 1 * deriv (D i) u 1 = 0 := by
    intro i u
    have hd : HasDerivAt (D i) (deriv (D i) u) u :=
      ((D.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
    have hd0 : HasDerivAt (fun u => D i u 0) (deriv (D i) u 0) u :=
      (EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hd
    have hd1 : HasDerivAt (fun u => D i u 1) (deriv (D i) u 1) u :=
      (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hd
    have hconst : (fun u => D i u 0 ^ 2 + D i u 1 ^ 2) = fun _ => (1 : ℝ) := by
      funext u
      rw [(hDi i u).1, (hDi i u).2]
      exact hcirc i u
    have hsum : HasDerivAt (fun u => D i u 0 ^ 2 + D i u 1 ^ 2)
        (2 * D i u 0 ^ (2 - 1) * deriv (D i) u 0 + 2 * D i u 1 ^ (2 - 1) * deriv (D i) u 1) u :=
      (hd0.pow 2).add (hd1.pow 2)
    rw [hconst] at hsum
    have := hsum.unique (hasDerivAt_const u (1 : ℝ))
    norm_num at this
    linarith
  have hi := hort i s
  have hj := hort j t
  have hc := hcirc i s
  rw [heq] at hi
  rw [← (hDi i s).1, ← (hDi i s).2, heq] at hc
  apply hdet
  -- two vectors orthogonal to a non-zero vector of the plane are parallel
  have hkey : D j t 0 * planeDet (deriv (D i) s) (deriv (D j) t) = 0 ∧
      D j t 1 * planeDet (deriv (D i) s) (deriv (D j) t) = 0 := by
    unfold planeDet
    constructor
    · linear_combination (deriv (D j) t 1) * hi - (deriv (D i) s 1) * hj
    · linear_combination (deriv (D i) s 0) * hj - (deriv (D j) t 0) * hi
  by_contra hcon
  have z0 : D j t 0 = 0 := by
    rcases mul_eq_zero.1 hkey.1 with h | h
    · exact h
    · exact absurd h hcon
  have z1 : D j t 1 = 0 := by
    rcases mul_eq_zero.1 hkey.2 with h | h
    · exact h
    · exact absurd h hcon
  rw [z0, z1] at hc
  norm_num at hc

/-- The torus `Knot.torusCobordism` is not generic: at each time strictly between `1 / 4` and
`3 / 4` its slice consists of two circles, one above the other, which are not drawn by a link
diagram. -/
theorem not_isGeneric_torusCobordism : ¬ torusCobordism.IsGeneric := by
  intro hgen
  refine (Set.Ioo_infinite (show (1 / 4 : ℝ) < 3 / 4 by norm_num)) (hgen.subset ?_)
  rintro t ⟨ht1, ht2⟩
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rintro ⟨n, L, D, hD, hL⟩
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ L.carrier ↔
      x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 ^ 2 + (t - 1 / 2) ^ 2 = 1 / 16 := fun x => by
    rw [hL]
    rfl
  have hpos : 0 < 1 / 16 - (t - 1 / 2) ^ 2 := by nlinarith
  set h := Real.sqrt (1 / 16 - (t - 1 / 2) ^ 2) with hh
  have hh0 : 0 < h := Real.sqrt_pos.2 hpos
  have hh2 : h ^ 2 = 1 / 16 - (t - 1 / 2) ^ 2 := Real.sq_sqrt hpos.le
  have hp : (!₂[1, 0, h] : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier := by
    rw [hmem]
    constructor
    · simp
    · simp only [Matrix.cons_val]
      linarith
  have hq : (!₂[1, 0, -h] : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier := by
    rw [hmem]
    constructor
    · simp
    · simp only [Matrix.cons_val]
      linarith [neg_sq h]
  obtain ⟨i, s, hs⟩ := Set.mem_iUnion.1 hp
  obtain ⟨j, u, hu⟩ := Set.mem_iUnion.1 hq
  have hs' : L i s = !₂[1, 0, h] := hs
  have hu' : L j u = !₂[1, 0, -h] := hu
  refine not_isProjectionOf_of_forall_sq_add_sq_eq_one hD (fun i s => ?_) (i := i) (j := j)
    (s := s) (t := u) ?_ ?_ ?_
  · exact ((hmem (L i s)).1 (Set.mem_iUnion.2 ⟨i, s, rfl⟩)).1
  · rw [hs', hu']
    simp
  · rw [hs', hu']
    simp
  · rw [hs', hu']
    simp only [Matrix.cons_val]
    intro hcon
    linarith

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- A change of time carries the slices of the first link cobordism to the slices of the second
one, in the same order: there is a strictly increasing bijection `θ` of the line, the identity
outside `[0, 1]`, such that the slice of the second surface at the time `θ t` is the slice of the
first one at the time `t`. -/
theorem IsTimeChange.exists_strictMono {S S' : LinkCobordism L₀ L₁} (h : S.IsTimeChange S') :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ Function.Surjective θ ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) ∧
      ∀ t, {x | (x, θ t) ∈ S'.carrier} = {x | (x, t) ∈ S.carrier} := by
  obtain ⟨θ, hθ, hpos, hid, himg, -⟩ := h
  have hmono : StrictMono θ := strictMono_of_deriv_pos hpos
  refine ⟨θ, hmono, surjective_of_eq_id_outside hθ.continuous (fun t ht => hid t (Or.inl ht))
    fun t ht => hid t (Or.inr ht), hid, fun t => ?_⟩
  ext x
  exact mem_iff_of_image_timeMap_eq hmono.injective himg t x

end LinkCobordism

/-- The sheared cylinder over a link with at least one component, for a nonzero vector, is not a
change of time of the product cobordism: at the time `1 / 2` its slice is a translate of the
link, which is not the link. -/
theorem not_isTimeChange_cylinder_shearedCylinder
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) :
    ¬ (LinkCobordism.cylinder L).IsTimeChange (shearedCylinder L e) := by
  intro h
  obtain ⟨θ, -, hsurj, -, hsl⟩ := h.exists_strictMono
  obtain ⟨t, ht⟩ := hsurj (1 / 2)
  obtain ⟨x, hx, hxe⟩ := L.exists_add_notMem_carrier he
  have h1 : x + e ∈ {x | (x, θ t) ∈ (shearedCylinder L e).carrier} := by
    show (x + e, θ t) ∈ (shearedCylinder L e).carrier
    rw [ht, mem_shearedCylinder_carrier, shearBump_half, one_smul, add_sub_cancel_right]
    exact hx
  rw [hsl t] at h1
  exact hxe h1

end Knot
