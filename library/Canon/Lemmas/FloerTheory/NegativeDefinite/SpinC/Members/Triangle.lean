/-
Triangles from arcs that lie in coordinate patches.
-/
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap

/-!
# Triangles from arcs in convex patches

Paths on three tori with additive turns for every map to the circle bound a triangle whose left
upper edge runs along the third path.  Arcs in each coordinate that are images of arcs of one
convex set have additive turns, so they bound such a triangle, and their parameters lift its
boundary.

## Main results

* `FloerTheory.NegativeDefinite.exists_isWhitneyTriangle_of_paths`: the triangle of three paths.
* `FloerTheory.NegativeDefinite.exists_triangle_of_patches`: the triangle of arcs in patches.
* `FloerTheory.NegativeDefinite.displacement_sub_displacement_of_turns`: middle paths whose angles
  differ by whole turns.
-/

noncomputable section

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open scoped Real unitInterval

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ}

/-- **A triangle from three paths** with additive turns: its second and third edges are the second
and third paths. -/
theorem exists_isWhitneyTriangle_of_paths (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) {Ta Tb Tc : Set (SymmetricProductSpace S d)}
    {x θ v : SymmetricProductSpace S d} (la : Path x v) (lb : Path x θ) (lc : Path θ v)
    (ha : ∀ r, la r ∈ Ta) (hb : ∀ r, lb r ∈ Tb) (hc : ∀ r, lc r ∈ Tc)
    (hsum : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) la =
      Circle.displacement (ClassExistence.productMap f) lb +
        Circle.displacement (ClassExistence.productMap f) lc) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyTriangle Ta Tb Tc x θ v u ∧
      (∀ τ ∈ Icc (π / 2) π, ∀ r : I, (r : ℝ) = 2 - 2 * τ / π →
        diskExtension u (Complex.exp (τ * Complex.I)) = lc r) ∧
      ∀ τ ∈ Icc π (3 * π / 2), ∀ r : I, (r : ℝ) = 3 - 2 * τ / π →
        diskExtension u (Complex.exp (τ * Complex.I)) = lb r := by
  have hbc : ∀ t : I, ((t : ℝ) ≤ 1 / 2 → (lb.trans lc) t ∈ Tb) ∧
      (1 / 2 ≤ (t : ℝ) → (lb.trans lc) t ∈ Tc) := fun t => by
    rw [Path.trans_apply]
    refine ⟨fun h => by rw [dif_pos h]; exact hb _, fun h => ?_⟩
    rcases h.eq_or_lt with e | e
    · rw [dif_pos e.ge, show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (by
        simp only [Icc.coe_one]; linarith), lb.target, ← lc.source]
      exact hc _
    · rw [dif_neg (not_le.2 e)]
      exact hc _
  obtain ⟨u, hu, hbd⟩ := Surgery.exists_isWhitneyDisk_of_turns hS hd la (lb.trans lc)
    (Tα := Ta) (Tβ := Tb ∪ Tc) ha
    (fun t => (le_total (t : ℝ) (1 / 2)).elim (fun h => Or.inl ((hbc t).1 h))
      fun h => Or.inr ((hbc t).2 h))
    fun f => by rw [Circle.displacement_trans, hsum f]
  obtain ⟨hu₁, hu₂, hu₃, -⟩ := id hu
  refine ⟨u, ⟨hu₁, fun z hz => ?_, hu₂, hu₃, fun z hz hr hi => ?_, fun z hz hr hi => ?_⟩,
    fun τ hτ r hr => ?_, fun τ hτ r hr => ?_⟩
  · have hh : ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) = 1 / 2 := rfl
    obtain rfl : WhitneyPath.strip (⟨1 / 2, by norm_num, by norm_num⟩, 0) = z := by
      refine Subtype.ext (Eq.trans ?_ hz.symm)
      rw [coe_strip_left, hh]
      norm_num [Complex.exp_pi_mul_I]
    rw [(hbd _).2, Path.trans_apply, dif_pos hh.le]
    exact (congrArg lb (Subtype.ext (by simp))).trans lb.target
  · obtain ⟨t, ht, hlo, -⟩ := Surgery.exists_strip_zero_eq hz hr
    obtain rfl : WhitneyPath.strip (t, 0) = z := Subtype.ext ht
    exact (hbd t).2 ▸ (hbc t).1 (hlo hi)
  · obtain ⟨t, ht, -, hhi⟩ := Surgery.exists_strip_zero_eq hz hr
    obtain rfl : WhitneyPath.strip (t, 0) = z := Subtype.ext ht
    exact (hbd t).2 ▸ (hbc t).2 (hhi hi)
  · have hr0 : 0 ≤ (r : ℝ) := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have ht : 1 / 2 + (r : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have he : Complex.exp (τ * Complex.I) = WhitneyPath.strip (⟨_, ht⟩, 0) := by
      rw [coe_strip_left]
      congr 3
      dsimp only
      rw [hr]
      field_simp
      ring
    rw [he, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd _).2,
      Path.trans_apply]
    split_ifs with h
    · obtain rfl : r = 0 := Subtype.ext (le_antisymm
        (show (r : ℝ) ≤ 0 by dsimp only at h; linarith) hr0)
      exact ((congrArg lb (Subtype.ext (by simp))).trans lb.target).trans lc.source.symm
    · exact congrArg lc (Subtype.ext (by simp only; ring))
  · have hr0 : 0 ≤ (r : ℝ) := r.2.1
    have hr1 : (r : ℝ) ≤ 1 := r.2.2
    have ht : (r : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have he : Complex.exp (τ * Complex.I) = WhitneyPath.strip (⟨_, ht⟩, 0) := by
      rw [coe_strip_left]
      congr 3
      dsimp only
      rw [hr]
      field_simp
      ring
    rw [he, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta, (hbd _).2,
      Path.trans_apply, dif_pos (show (r : ℝ) / 2 ≤ 1 / 2 by linarith)]
    exact congrArg lb (Subtype.ext (by simp only; ring))

omit [RiemannSurface S] [Nonempty S] in
/-- The affine parameters between two reals stay in their interval. -/
theorem mul_add_mem_uIcc (s t : ℝ) (r : I) : (1 - (r : ℝ)) * s + r * t ∈ uIcc s t := by
  have h0 : (0 : ℝ) ≤ r := r.2.1
  have h1 : (r : ℝ) ≤ 1 := r.2.2
  rw [← segment_eq_uIcc]
  exact ⟨1 - r, r, by linarith, h0, by ring, rfl⟩

/-- **A triangle from arcs in patches.**  In each coordinate let an arc of the first family, one of
the second and one of the third be images of three arcs of a convex set that close up.  Then they
bound a triangle, their turns are additive and the parameters of the second and third lift its
boundary. -/
theorem exists_triangle_of_patches (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) {a b c : Fin d → Circle → S} (i : Equiv.Perm (Fin d))
    {D : Fin d → Set (ℝ × ℝ)} (hD : ∀ k, Convex ℝ (D k)) {G : Fin d → ℝ × ℝ → S}
    (hG : ∀ k, ContinuousOn (G k) (D k)) {α β φ φ' γ γ' : Fin d → ℝ}
    {qa qb qc : Fin d → ℝ → ℝ × ℝ}
    (hqa : ∀ k, ContinuousOn (qa k) (uIcc (α k) (β k)))
    (hqb : ∀ k, ContinuousOn (qb k) (uIcc (φ k) (φ' k)))
    (hqc : ∀ k, ContinuousOn (qc k) (uIcc (γ k) (γ' k)))
    (hma : ∀ k, ∀ t ∈ uIcc (α k) (β k), qa k t ∈ D k ∧
      G k (qa k t) = a (i k) (Circle.exp t))
    (hmb : ∀ k, ∀ t ∈ uIcc (φ k) (φ' k), qb k t ∈ D k ∧ G k (qb k t) = b k (Circle.exp t))
    (hmc : ∀ k, ∀ t ∈ uIcc (γ k) (γ' k), qc k t ∈ D k ∧ G k (qc k t) = c k (Circle.exp t))
    (hx : ∀ k, qa k (α k) = qb k (φ k)) (hv : ∀ k, qa k (β k) = qc k (γ k))
    (hθ : ∀ k, qb k (φ' k) = qc k (γ' k)) {x θ v : SymmetricProductSpace S d}
    (hxe : SymmetricProductSpace.mk (fun k => b k (Circle.exp (φ k))) = x)
    (hve : SymmetricProductSpace.mk (fun k => c k (Circle.exp (γ k))) = v)
    (hθe : SymmetricProductSpace.mk (fun k => b k (Circle.exp (φ' k))) = θ) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (vb vc : Fin d → ℝ → ℝ)
      (la : Path x v) (lb : Path x θ) (lc : Path θ v),
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v u ∧
      IsBoundaryLift c u (π / 2) π vc ∧ (∀ k, vc k (π / 2) = γ k ∧ vc k π = γ' k) ∧
      IsBoundaryLift b u π (3 * π / 2) vb ∧ (∀ k, vb k π = φ' k ∧ vb k (3 * π / 2) = φ k) ∧
      (∀ r, la r ∈ torus (range ∘ a)) ∧
      (∀ r, lb r = SymmetricProductSpace.mk
        fun k => b k (Circle.exp ((1 - (r : ℝ)) * φ k + r * φ' k))) ∧
      (∀ r, lc r ∈ torus (range ∘ c)) ∧
      ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) la =
        Circle.displacement (ClassExistence.productMap f) lb +
          Circle.displacement (ClassExistence.productMap f) lc := by
  have hmem : ∀ (q : ℝ → ℝ × ℝ) (s t : ℝ), ContinuousOn q (uIcc s t) →
      Continuous fun r : I => q ((1 - (r : ℝ)) * s + r * t) := fun q s t hq =>
    hq.comp_continuous (by fun_prop) (mul_add_mem_uIcc s t)
  -- the arcs in the patches
  let Pa : ∀ k, Path (⟨qa k (α k), (hma k _ left_mem_uIcc).1⟩ : D k)
      ⟨qc k (γ k), (hmc k _ left_mem_uIcc).1⟩ := fun k =>
    { toFun := fun r => ⟨qa k ((1 - (r : ℝ)) * α k + r * β k),
        (hma k _ (mul_add_mem_uIcc _ _ r)).1⟩
      continuous_toFun := (hmem _ _ _ (hqa k)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [hv]) }
  let Pb : ∀ k, Path (⟨qa k (α k), (hma k _ left_mem_uIcc).1⟩ : D k)
      ⟨qc k (γ' k), (hmc k _ right_mem_uIcc).1⟩ := fun k =>
    { toFun := fun r => ⟨qb k ((1 - (r : ℝ)) * φ k + r * φ' k),
        (hmb k _ (mul_add_mem_uIcc _ _ r)).1⟩
      continuous_toFun := (hmem _ _ _ (hqb k)).subtype_mk _
      source' := Subtype.ext (by simp [hx])
      target' := Subtype.ext (by simp [hθ]) }
  let Pc : ∀ k, Path (⟨qc k (γ' k), (hmc k _ right_mem_uIcc).1⟩ : D k)
      ⟨qc k (γ k), (hmc k _ left_mem_uIcc).1⟩ := fun k =>
    { toFun := fun r => ⟨qc k ((1 - (r : ℝ)) * γ' k + r * γ k),
        (hmc k _ (uIcc_comm (γ k) (γ' k) ▸ mul_add_mem_uIcc _ _ r)).1⟩
      continuous_toFun := (hmem _ _ _ (uIcc_comm (γ k) (γ' k) ▸ hqc k)).subtype_mk _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  -- their images
  have hGc : ∀ k, Continuous fun p : D k => G k p := fun k => (hG k).domRestrict
  set A := fun k => (Pa k).map (hGc k)
  set B := fun k => (Pb k).map (hGc k)
  set C := fun k => (Pc k).map (hGc k)
  have hA : ∀ k r, A k r = a (i k) (Circle.exp ((1 - (r : ℝ)) * α k + r * β k)) := fun k r =>
    (hma k _ (mul_add_mem_uIcc _ _ r)).2
  have hB : ∀ k r, B k r = b k (Circle.exp ((1 - (r : ℝ)) * φ k + r * φ' k)) := fun k r =>
    (hmb k _ (mul_add_mem_uIcc _ _ r)).2
  have hC : ∀ k r, C k r = c k (Circle.exp ((1 - (r : ℝ)) * γ' k + r * γ k)) := fun k r =>
    (hmc k _ (uIcc_comm (γ k) (γ' k) ▸ mul_add_mem_uIcc _ _ r)).2
  have e₀ : x = SymmetricProductSpace.mk fun k => G k (qa k (α k)) := by
    rw [← hxe]
    exact congrArg _ (funext fun k => by rw [hx k, (hmb k _ left_mem_uIcc).2])
  have e₁ : v = SymmetricProductSpace.mk fun k => G k (qc k (γ k)) := by
    rw [← hve]
    exact congrArg _ (funext fun k => by rw [(hmc k _ left_mem_uIcc).2])
  have e₂ : θ = SymmetricProductSpace.mk fun k => G k (qc k (γ' k)) := by
    rw [← hθe]
    exact congrArg _ (funext fun k => by rw [← hθ k, (hmb k _ right_mem_uIcc).2])
  set la : Path x v := ((Path.pi A).map SymmetricProductSpace.mk.continuous).cast e₀ e₁
  set lb : Path x θ := ((Path.pi B).map SymmetricProductSpace.mk.continuous).cast e₀ e₂
  set lc : Path θ v := ((Path.pi C).map SymmetricProductSpace.mk.continuous).cast e₂ e₁
  have hla : ∀ r, la r ∈ torus (range ∘ a) := fun r => by
    refine ⟨fun k => A (i.symm k) r, fun k => ⟨Circle.exp ((1 - (r : ℝ)) * α (i.symm k) +
      r * β (i.symm k)), ?_⟩, Transport.mk_comp_perm (fun k => A k r) i.symm⟩
    show _ = A (i.symm k) r
    rw [hA, i.apply_symm_apply]
  have hlb : ∀ r, lb r = SymmetricProductSpace.mk
      fun k => b k (Circle.exp ((1 - (r : ℝ)) * φ k + r * φ' k)) := fun r =>
    congrArg SymmetricProductSpace.mk (funext fun k => hB k r)
  have hlc : ∀ r, lc r ∈ torus (range ∘ c) := fun r =>
    ⟨fun k => C k r, fun k => ⟨_, (hC k r).symm⟩, rfl⟩
  have hsum : ∀ f : C(S, Circle), Circle.displacement (ClassExistence.productMap f) la =
      Circle.displacement (ClassExistence.productMap f) lb +
        Circle.displacement (ClassExistence.productMap f) lc := fun f => by
    rw [Joined.displacement_productMap, Joined.displacement_productMap,
      Joined.displacement_productMap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := (hD k).contractibleSpace ⟨_, (hma k _ left_mem_uIcc).1⟩
    rw [← Circle.displacement_trans, ← Path.map_trans]
    exact Circle.displacement_homotopic f
      ((SimplyConnectedSpace.paths_homotopic (Pa k) ((Pb k).trans (Pc k))).map ⟨_, hGc k⟩)
  obtain ⟨u, hu, hedge, hedgeb⟩ := exists_isWhitneyTriangle_of_paths hS hd la lb lc hla
    (Tb := torus (range ∘ b)) (fun r => hlb r ▸ ⟨_, fun k => ⟨_, rfl⟩, rfl⟩) hlc hsum
  refine ⟨u, fun k τ => (1 - (3 - 2 * τ / π)) * φ k + (3 - 2 * τ / π) * φ' k,
    fun k τ => (1 - (2 - 2 * τ / π)) * γ' k + (2 - 2 * τ / π) * γ k, la, lb, lc, hu,
    ⟨fun k => by fun_prop, fun τ hτ => ?_⟩, fun k => ⟨?_, ?_⟩,
    ⟨fun k => by fun_prop, fun τ hτ => ?_⟩, fun k => ⟨?_, ?_⟩, hla, hlb, hlc, hsum⟩
  · have hr : 2 - 2 * τ / π ∈ Icc (0 : ℝ) 1 := by
      have h1 : τ / π ∈ Icc (1 / 2 : ℝ) 1 := ⟨by rw [le_div_iff₀ Real.pi_pos]; linarith [hτ.1],
        by rw [div_le_iff₀ Real.pi_pos]; linarith [hτ.2]⟩
      rw [mul_div_assoc]
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    rw [hedge τ hτ ⟨_, hr⟩ rfl]
    exact congrArg _ (funext fun k => (hC k ⟨_, hr⟩).symm)
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    ring
  · have hr : 3 - 2 * τ / π ∈ Icc (0 : ℝ) 1 := by
      have h1 : τ / π ∈ Icc (1 : ℝ) (3 / 2) := ⟨by rw [le_div_iff₀ Real.pi_pos]; linarith [hτ.1],
        by rw [div_le_iff₀ Real.pi_pos]; linarith [hτ.2]⟩
      rw [mul_div_assoc]
      exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
    rw [hedgeb τ hτ ⟨_, hr⟩ rfl]
    exact (hlb ⟨_, hr⟩).symm
  · dsimp only
    field_simp
    ring
  · dsimp only
    field_simp
    ring

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **Middle paths whose final angles differ by whole turns** differ in their turns by the degrees
on these circles. -/
theorem displacement_sub_displacement_of_turns {b : Fin d → Circle → S}
    (hb : ∀ k, Continuous (b k)) {x y x' y' : SymmetricProductSpace S d} (p : Path x y)
    (p' : Path x' y') {φ φ' : Fin d → ℝ} (N : Fin d → ℤ)
    (hp : ∀ r, p r = SymmetricProductSpace.mk
      fun k => b k (Circle.exp ((1 - (r : ℝ)) * φ k + r * φ' k)))
    (hp' : ∀ r, p' r = SymmetricProductSpace.mk
      fun k => b k (Circle.exp ((1 - (r : ℝ)) * φ k + r * (φ' k + N k * (2 * π)))))
    (f : C(S, Circle)) :
    Circle.displacement (ClassExistence.productMap f) p' -
        Circle.displacement (ClassExistence.productMap f) p =
      ∑ k, N k * Circle.degree (f.comp ⟨b k, hb k⟩) := by
  choose H hH using fun k => Circle.exists_lift (f.comp ⟨b k, hb k⟩)
  have key : ∀ {z z' : SymmetricProductSpace S d} (q : Path z z') (L : Fin d → C(I, ℝ)),
      (∀ r, q r = SymmetricProductSpace.mk fun k => b k (Circle.exp (L k r))) →
      Circle.displacement (ClassExistence.productMap f) q =
        ∑ k, (H k (L k 1) - H k (L k 0)) / (2 * π) := fun q L hq => by
    rw [Circle.displacement_eq _ q ⟨fun r => ∑ k, H k (L k r), by fun_prop⟩ fun r => by
      rw [hq r, ClassExistence.productMap_mk]
      change Circle.exp (∑ k, H k (L k r)) = _
      exact (map_sum Circle.expHom (fun k => H k (L k r)) Finset.univ).trans
        (congrArg _ (funext fun k => hH k _))]
    simp only [ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [key p (fun k => ⟨fun r => (1 - (r : ℝ)) * φ k + r * φ' k, by fun_prop⟩) hp,
    key p' (fun k => ⟨fun r => (1 - (r : ℝ)) * φ k + r * (φ' k + N k * (2 * π)), by fun_prop⟩) hp',
    ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, sub_self, zero_mul, zero_add,
    sub_zero, one_mul, add_zero]
  rw [Circle.lift_add_int_mul (H k).continuous (hH k)]
  field_simp
  ring

end FloerTheory.NegativeDefinite

end
