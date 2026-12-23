/-
The orientations of a determinant line: framings give one orientation exactly when their relative
sign is one, and a basis of the kernel of an operator that is onto gives one.
-/
import Canon.InstantonFloer.Admissible.Orientation
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings

/-!
# The two orientations of a determinant line

For an operator that is linear on the weighted Sobolev spaces of all small weights, two framings
give one orientation exactly when their relative sign is one.  When the relative signs of framings
do not depend on the weight, there are two orientations as soon as there is a framing.  If the
operator is onto, a basis of its kernel gives one of them, and the basis with two vectors exchanged
gives the other one.

## Main results

* `InstantonFloer.Admissible.mk_eq_mk_iff`: when two framings give one orientation.
* `InstantonFloer.Admissible.card_determinantOrientation`: there are two orientations.
* `InstantonFloer.Admissible.IsKernelOrientation.unique`: a basis gives at most one orientation.
* `InstantonFloer.Admissible.IsKernelOrientation.exists_swap`: two vectors exchanged.
* `InstantonFloer.Admissible.IsKernelOrientation.existsUnique`: the vectors are a basis.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory InstantonWeb
open SingularInstanton (Border IsLinearOn)

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {D : FramePairPath A → FramePairPath A}
  {b c : Border (FramePairPath A) (FramePairPath A)} {k : ℕ} {v : Fin k → FramePairPath A}
  {o o' : DetOrientation P D}

/-- An operator with an oriented kernel is onto. -/
theorem IsKernelOrientation.surjOn (h : DetOrientation.IsGivenByKernel o v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), SurjOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) := by
  obtain ⟨-, b, ⟨hb, -⟩, hb0, -⟩ := h
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain rfl : m = 0 := hb0
  filter_upwards [hb.2] with ε h f hf
  obtain ⟨x, ⟨hx, hx'⟩, -⟩ := h.2.2.2.2 f hf 0
  refine ⟨x.1, hx, ?_⟩
  have h1 : extend P ε D x.1 +
      ∑ j : Fin 0, x.2 j • (Submodule.Quotient.mk (ψ j) : SectionClass A) = f :=
    congrArg Prod.fst hx'
  simpa using h1

variable (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
  IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0))

include hD

/-- Two framings give one orientation exactly when their relative sign is one. -/
theorem mk_eq_mk_iff (hb : IsFraming P D b) (hc : IsFraming P D c) :
    (Quot.mk _ ⟨b, hb⟩ : DetOrientation P D) = Quot.mk _ ⟨c, hc⟩ ↔
      HasRelSign P D b c 1 := by
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have key : ∀ b c : {b : Border (FramePairPath A) (FramePairPath A) // IsFraming P D b},
      Relation.EqvGen (fun b c => HasRelSign P D b.1 c.1 1) b c → HasRelSign P D b.1 c.1 1 := by
    intro b c h
    induction h with
    | rel _ _ h => exact h
    | refl b => exact b.2.hasRelSign_self hD
    | symm _ _ _ h => exact h.symm hD
    | trans b c e _ _ h h' => simpa using h.mul hD b.2 c.2 e.2 h'
  exact key _ _ (Quot.eqvGen_exact h)

/-- The determinant line has two orientations as soon as there is a framing, when the relative signs
of framings do not depend on the weight. -/
theorem card_determinantOrientation (hb : IsFraming P D b)
    (hs : ∀ c, IsFraming P D c → HasRelSign P D c b 1 ∨ HasRelSign P D c b (-1)) :
    Nat.card (DetOrientation P D) = 2 := by
  obtain ⟨c, hc, hcb⟩ := hb.exists_hasRelSign_neg hD
  have hne : (Quot.mk _ ⟨c, hc⟩ : DetOrientation P D) ≠ Quot.mk _ ⟨b, hb⟩ := fun h => by
    obtain ⟨ε, h1, h2⟩ := (hcb.and ((mk_eq_mk_iff hD hc hb).1 h)).exists
    rw [h1] at h2
    norm_num at h2
  refine Nat.card_eq_two_iff.2 ⟨_, _, hne, eq_univ_of_forall fun o => ?_⟩
  obtain ⟨⟨e, he⟩, rfl⟩ := Quot.exists_rep o
  rcases hs e he with h | h
  · exact Or.inr ((mk_eq_mk_iff hD he hb).2 h)
  · exact Or.inl ((mk_eq_mk_iff hD he hc).2 (by simpa using h.mul hD he hb hc (hcb.symm hD)))

/-- Reversing an equation in two framings of one orientation gives framings of one orientation. -/
theorem mk_negRow_eq {hb : IsFraming P D b} {hc : IsFraming P D c}
    (h : (Quot.mk _ ⟨b, hb⟩ : DetOrientation P D) = Quot.mk _ ⟨c, hc⟩) (i : Fin b.n)
    (j : Fin c.n) : (Quot.mk _ ⟨_, hb.negRow i⟩ : DetOrientation P D) =
      Quot.mk _ ⟨_, hc.negRow j⟩ :=
  (mk_eq_mk_iff hD _ _).2 (by
    simpa using (((((mk_eq_mk_iff hD hb hc).1 h).negRow hD i).symm hD).negRow hD j).symm hD)

/-- Reversing an equation of a framing gives the other orientation. -/
theorem mk_negRow_ne (hb : IsFraming P D b) (i : Fin b.n) :
    (Quot.mk _ ⟨_, hb.negRow i⟩ : DetOrientation P D) ≠ Quot.mk _ ⟨b, hb⟩ := fun h => by
  obtain ⟨ε, h1, h2⟩ := (((mk_eq_mk_iff hD _ _).1 h).and
    ((hb.hasRelSign_self hD).negRow hD i)).exists
  exact absurd (h1.symm.trans h2) (by norm_num)

/-- Two vectors of a basis exchanged give the orientation of a framing with a reversed equation. -/
theorem IsKernelOrientation.swap {hb : IsFraming P D b}
    (h : DetOrientation.IsGivenByKernel (Quot.mk _ ⟨b, hb⟩ : DetOrientation P D) v) (l : Fin b.n)
    {i j : Fin k} (hij : i ≠ j) :
    DetOrientation.IsGivenByKernel (Quot.mk _ ⟨_, hb.negRow l⟩ : DetOrientation P D)
      (v ∘ Equiv.swap i j) := by
  obtain ⟨h, c, ⟨hc, he⟩, hm, hn, hd⟩ := h
  obtain ⟨m, n, ψ, Q, N⟩ := c
  obtain rfl : n = k := hn
  refine ⟨fun l => h _, Border.negRow ⟨m, n, ψ, Q, N⟩ i,
    ⟨hc.negRow i, mk_negRow_eq hD he i l⟩, hm, rfl, ?_⟩
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r l => Q (v l) r
  have h1 : (Matrix.of fun r l => Function.update (Q (v (Equiv.swap i j l))) i
      (-Q (v (Equiv.swap i j l)) i) r) =
      (R.updateRow i ((-1 : ℝ) • R i)).submatrix id (Equiv.swap i j) := by
    ext r l
    by_cases hr : r = i
    · subst hr
      simp [R]
    · simp [R, Function.update_of_ne hr, Matrix.updateRow_ne hr]
  have h2 : 0 < (Matrix.of fun r l => Function.update (Q (v (Equiv.swap i j l))) i
      (-Q (v (Equiv.swap i j l)) i) r).det := by
    rw [h1, Matrix.det_permute', Equiv.Perm.sign_swap hij, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self]
    have h3 : 0 < R.det := hd
    simpa using h3
  exact h2

/-- Two vectors of a basis exchanged give the other orientation. -/
theorem IsKernelOrientation.exists_swap (h : DetOrientation.IsGivenByKernel o v) {i j : Fin k}
    (hij : i ≠ j) : ∃ o' ≠ o, DetOrientation.IsGivenByKernel o' (v ∘ Equiv.swap i j) := by
  obtain ⟨-, b, ⟨hb, rfl⟩, -, hn, -⟩ := id h
  exact ⟨_, mk_negRow_ne hD hb (Fin.cast hn.symm i), IsKernelOrientation.swap hD h _ hij⟩

variable (hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, (Submodule.Quotient.mk (v j) : SectionClass A) ∈
    sobolevSpace P ε 1 ∧ extend P ε D (Submodule.Quotient.mk (v j)) = 0)

include hv

/-- A basis of the kernel gives at most one orientation. -/
theorem IsKernelOrientation.unique (h : DetOrientation.IsGivenByKernel o v)
    (h' : DetOrientation.IsGivenByKernel o' v) : o = o' := by
  obtain ⟨-, b, ⟨hb', rfl⟩, hb, hn, hd⟩ := h
  obtain ⟨-, c, ⟨hc', rfl⟩, hc, hm, he⟩ := h'
  exact Quot.sound (hasRelSign_of_det_pos hD hv hb' hc' hb hc hn hm hd he)

/-- The vectors that orient a kernel are a basis of it. -/
theorem IsKernelOrientation.existsUnique (h : DetOrientation.IsGivenByKernel o v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ∈ sobolevSpace P ε 1, extend P ε D u = 0 →
      ∃! c : Fin k → ℝ, ∑ j, c j • (Submodule.Quotient.mk (v j) : SectionClass A) = u := by
  obtain ⟨-, b, ⟨hb, -⟩, hb0, hn, hd⟩ := h
  have h1 := hb.1.classBorder_mk
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain rfl : m = 0 := hb0
  obtain rfl : n = k := hn
  let R : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r l => Q (v l) r
  have hR : IsUnit R.det := (ne_of_gt (show 0 < R.det from hd)).isUnit
  filter_upwards [hD, hb.2, hv] with ε hD h hv u hu hu'
  obtain ⟨⟨E, hE, hE'⟩, F, hF⟩ := hD
  rw [← hE] at h hv hu
  obtain ⟨-, -, hadd, hsmul, huniq⟩ := h
  let q : E →ₗ[ℝ] Fin n → ℝ :=
    { toFun := fun u => Q (u : SectionClass A).out
      map_add' := fun u v => hadd u u.2 v v.2
      map_smul' := fun c u => hsmul c u u.2 }
  let w : Fin n → E := fun j => ⟨_, (hv j).1⟩
  have hq (c : Fin n → ℝ) : q (∑ j, c j • w j) = R.mulVec c := by
    rw [map_sum]
    funext i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm]
    exact congrArg (· * c j) (congrFun (h1 (v j)) i)
  have hw (c : Fin n → ℝ) : ((∑ j, c j • w j : E) : SectionClass A) =
      ∑ j, c j • (Submodule.Quotient.mk (v j) : SectionClass A) := by
    simp [w]
  have hx (x : E) (hx : extend P ε D x = 0) (hx' : q x = q ⟨u, hu⟩) : (x : SectionClass A) = u := by
    have h2 (x : E) (h : extend P ε D x = 0) : Border.extend (extend P ε D)
        (fun j => (Submodule.Quotient.mk (ψ j) : SectionClass A)) (fun u => Q u.out) N
          ((x : SectionClass A), 0) = (0, q x) := Prod.ext (by simp [Border.extend, h])
      (by
        simp only [Border.extend, Matrix.mulVec_zero, add_zero]
        rfl)
    refine congrArg Prod.fst ((huniq 0 (hF ▸ F.zero_mem) (q ⟨u, hu⟩)).unique (y₁ := (x, 0))
      (y₂ := (u, 0)) ⟨x.2, (h2 x hx).trans (congrArg (Prod.mk 0) hx')⟩ ⟨hu, h2 ⟨u, hu⟩ hu'⟩)
  refine ⟨R⁻¹.mulVec (q ⟨u, hu⟩), ?_, fun c hc => ?_⟩
  · refine (hw _).symm.trans (hx _ ?_ ?_)
    · have h3 : hE'.mk' _ (∑ j, (R⁻¹.mulVec (q ⟨u, hu⟩)) j • w j) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul]
        exact (congrArg _ (hv j).2).trans (smul_zero _)
      exact h3
    · rw [hq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hR, Matrix.one_mulVec]
  · have h2 : q (∑ j, c j • w j) = q ⟨u, hu⟩ := congrArg q (Subtype.ext ((hw c).trans hc))
    rw [← h2, hq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hR, Matrix.one_mulVec]

end InstantonFloer.Admissible
