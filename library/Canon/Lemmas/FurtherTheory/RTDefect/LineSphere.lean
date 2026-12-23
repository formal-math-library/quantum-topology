/-
The sphere around an inner point of a line.
-/
import Canon.Lemmas.DefectTQFT.Bord.TransverseSpheres
import Canon.Lemmas.FurtherTheory.RTDefect.JoinSuspension

/-!
# Spheres around points of a stratum

The suspension of the sphere around a stratum is a decorated sphere, in every dimension.  Around a
line of dimension three it is the sphere of a point that divides the line.

## Main results

* `DefectTQFT.StratifiedComplex.IsDefectSphere.suspension`: the suspension of a decorated sphere.
* `FurtherTheory.RTDefect.isDefectSphere_lineSphere`: the sphere of a point on a line.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n : ℕ} {L : Fin (n + 1) → Type u}
  {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}

/-- The suspension of the sphere around a stratum is modelled on the adjacency maps: the link of a
pole is that sphere, and the link of another vertex is the suspension of its link in the sphere. -/
theorem isModelledAt_joinSphere {i : Fin n} (hi : 0 < (i : ℕ)) {y : L i.castSucc}
    {S : StratifiedComplex L (i + 1)} (hy : Class.mk S = adj i y 1)
    (hS : ∀ v ∈ S.vertices, IsModelledAt adj S v) {v : ℕ}
    (hv : v ∈ (joinSphere i ⟨i.castSucc, y⟩ (-1) S).vertices) :
    IsModelledAt adj (joinSphere i ⟨i.castSucc, y⟩ (-1) S) v := by
  set x : Σ i, L i := ⟨i.castSucc, y⟩ with hx
  set P := joinSphere (i : ℕ) x (-1) S with hP
  obtain ⟨hs, hl, ho⟩ := isSuspension_joinSphere (x := x) (c := i) rfl (-1) S
  have hlink : P.link 2 = joinSphere (i + 1) x (-1) S := link_joinSphere (x := x) (k := 0) rfl
  by_cases h2 : v = 2
  · subst h2
    exact ⟨x, -1, hl, le_rfl, Or.inr ⟨i, y, 1, S, rfl, hy, fun _ => (mul_one _).trans ho.symm,
      fun _ => rfl, fun h => absurd h hi.ne', hlink ▸ equivalence_equivalent.refl _⟩⟩
  by_cases h0 : v = 0
  · subst h0
    refine ⟨x, 1, hs.apex_right.1.trans hl, le_rfl, Or.inr ⟨i, y, 1, S, rfl, hy, fun _ => ?_,
      fun _ => rfl, fun _ => rfl, ?_⟩⟩
    · rw [hs.apex_right.2 ⟨x, hl, by simp [hx, add_comm]⟩, ho]
      simp
    · rw [hs.link_right, hlink, reverse_joinSphere, neg_neg]
      exact equivalence_equivalent.refl _
  have hinj : Function.Injective fun a : ℕ => 2 * a + 1 := fun a b h => by simpa using h
  have hmap : P.link 2 = S.map (2 * · + 1) := hlink.trans (joinSphere_eq_map (x := x) S)
  have hins : P.label (insert 2 {v}) = P.label {v} :=
    hs.label_insert {v} hv (by simpa using Ne.symm h2) (by simpa using Ne.symm h0)
  have hv2 : {v} ∈ (P.link 2).faces := mem_faces_link.2
    ⟨by simpa using Ne.symm h2, singleton_nonempty v, mem_faces.2 (hins ▸ hv)⟩
  obtain ⟨w, hw, rfl⟩ : v ∈ (2 * · + 1) '' S.vertices := by
    rw [← vertices_map hinj.injOn, ← hmap]
    exact hv2
  have hlab : P.label {2 * w + 1} = S.label {w} := by
    rw [← hins, ← label_link_of_mem hv2, hmap]
    exact label_map_image (s := {w}) hinj.injOn (subset_vertexFinset hw)
  obtain ⟨z, o, hz, hc, hcase⟩ := hS w hw
  have key : ∀ T : StratifiedComplex L (z.1 + 1), ((z.1 : ℕ) = i + 1 → o = S.orient {w}) →
      Equivalent (S.link w) (joinSphere (i + 1 + 1) z o T) →
      Equivalent (P.link (2 * w + 1)) (joinSphere (i + 1) z (-o) T) := fun T hoz e => by
    have h2w : {2} ∈ (P.link (2 * w + 1)).faces := mem_faces_link.2
      ⟨by simp, singleton_nonempty 2, by rw [pair_comm, mem_faces, hins]; exact hv⟩
    refine (hs.link hv h2 h0).equivalent_joinSphere hc ?_ (fun hzi => ?_) ?_
    · rw [label_link_of_mem h2w, pair_comm, hins, hlab, hz]
    · have hT : (P.link 2).IsTop {2 * w + 1} :=
        ⟨z, by rw [label_link_of_mem hv2, hins, hlab, hz], by rw [card_singleton]; omega⟩
      have hT' : (P.link (2 * w + 1)).IsTop {2} :=
        ⟨z, by rw [label_link_of_mem h2w, pair_comm, hins, hlab, hz], by
          rw [card_singleton]; omega⟩
      have hS' := (orient_map_image hinj.injOn
        (show S.IsTop {w} from ⟨z, hz, by rw [card_singleton]; omega⟩)).2
      rw [image_singleton, ← hmap, orient_link hT] at hS'
      rw [orient_link hT', pair_comm, hoz hzi, shuffleSign_singleton_swap (Ne.symm h2), mul_neg,
        hS']
      simp [relabelSign, filter_singleton]
    · rw [link_link h2, hmap, link_map hinj.injOn hw, ← reverse_joinSphere]
      obtain ⟨e'⟩ := e
      obtain ⟨m, -⟩ := exists_iso_map (S.link w) (hinj.injOn (s := (S.link w).vertices))
      exact ⟨(m.symm.trans e').reverse⟩
  refine ⟨z, -o, hlab.trans hz, by omega, ?_⟩
  rcases hcase with ⟨hlast, hoz, e⟩ | ⟨j, y', ε, T, rfl, hT, hoz, hε, -, e⟩
  · exact Or.inl ⟨hlast, fun h => by omega, key _ hoz e⟩
  · have hj : (i : ℕ) + 1 ≤ j := hc
    obtain rfl := hε (by omega)
    exact Or.inr ⟨j, y', 1, T, rfl, hT, fun h => by omega, fun _ => rfl, fun h => by omega,
      key T (fun h => by rw [← hoz h, mul_one]) e⟩

/-- The suspension of the sphere around a stratum is a decorated sphere. -/
theorem IsDefectSphere.suspension {i : ℕ} (hi : i + 1 < n) {y : L (Fin.castSucc ⟨i + 1, hi⟩)}
    {S : StratifiedComplex L (i + 1 + 1)} (hS : IsDefectSphere adj (i := ⟨i + 1, hi⟩) S)
    (hy : Class.mk S = adj ⟨i + 1, hi⟩ y 1) (o : ℤˣ) :
    IsDefectSphere adj (i := ⟨i, Nat.lt_of_succ_lt hi⟩) (joinSphere (i + 1) ⟨_, y⟩ o S) := by
  set x : Σ i, L i := ⟨Fin.castSucc ⟨i + 1, hi⟩, y⟩
  have h : IsDefectSphere adj (i := ⟨i, Nat.lt_of_succ_lt hi⟩) (joinSphere (i + 1) x (-1) S) := by
    refine ⟨fun v hv => isModelledAt_joinSphere (i := ⟨i + 1, hi⟩) i.succ_pos hy hS.1 hv, ?_⟩
    obtain ⟨o', ⟨e⟩⟩ := hS.2
    obtain ⟨hs, hl, -⟩ := isSuspension_joinSphere (x := x) (c := i + 1) rfl (-1) S
    refine ⟨o', hs.underlying.equivalent_joinSphere hi.le (congrArg (Option.map _) hl)
      (fun h => absurd h hi.ne') ?_⟩
    have hinj : Function.Injective fun a : ℕ => 2 * a + 1 := fun a b h => by simpa using h
    obtain ⟨m, -⟩ := exists_iso_map S.underlying hinj.injOn
    have hlink : (joinSphere (i + 1) x (-1) S).link 2 = S.map (2 * · + 1) :=
      (link_joinSphere (x := x) (k := 0) rfl).trans (joinSphere_eq_map (x := x) S)
    rw [link_underlying, hlink, map_underlying hinj]
    exact ⟨m.symm.trans e⟩
  rcases Int.units_eq_one_or o with rfl | rfl
  · have h' := h.reverse
    rwa [reverse_joinSphere, neg_neg] at h'
  · exact h

end DefectTQFT.StratifiedComplex

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} (adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1))

/-- The suspension of the circle around a line is a decorated sphere; the line meets it at the poles
`0`, with negative sign, and `2`, with positive sign. -/
theorem isDefectSphere_lineSphere {n : ℕ} {wall : Fin n → L 2 × ℤˣ} {region : ℕ → L 3}
    (src tgt : L 2 → L 3)
    (hadj : ∀ y : L 2, adj 2 y 1 = Class.mk (twoPointSphere (src y) (tgt y)))
    (hside : ∀ i : Fin n,
      region ((i + n - 1) % n) =
          (if (wall i).2 = 1 then src (wall i).1 else tgt (wall i).1) ∧
        region i = (if (wall i).2 = 1 then tgt (wall i).1 else src (wall i).1))
    {x : L 1} (hx : adj 1 x 1 = Class.mk (circleSphere wall region).reverse) :
    IsDefectSphere adj (i := 0) (joinSphere 1 ⟨1, x⟩ 1 (circleSphere wall region).reverse) :=
  IsDefectSphere.suspension (i := 0) (by norm_num)
    (isDefectSphere_circleSphere adj src tgt hadj hside).reverse hx.symm 1

end FurtherTheory.RTDefect

end
