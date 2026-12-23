/-
Orientations of determinant lines and the framings that give them.
-/
import Canon.InstantonFloer.Admissible.Orientation.DeterminantLine
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings

/-!
# Orientations of determinant lines and framings

For an operator that is linear on the weighted Sobolev spaces of all small weights, two framings
give the same orientation if and only if their relative sign is one.  If relative signs are `1` or
`-1`, there are two orientations as soon as there is a framing.  A basis of the kernel gives one
orientation, and another basis the same one if and only if the change of bases is positive.

## Main results

* `InstantonFloer.Admissible.DetOrientation.isGivenBy_iff`: the framings of an orientation.
* `InstantonFloer.Admissible.DetOrientation.card_eq_two`: there are two orientations.
* `InstantonFloer.Admissible.DetOrientation.IsGivenByKernel.eq`: a basis gives one orientation.
* `InstantonFloer.Admissible.DetOrientation.IsGivenByKernel.iff_det_pos`: another basis.
-/

open scoped Topology
open Set Filter InstantonWeb
open SingularInstanton (Border IsLinearOn)

noncomputable section

namespace InstantonFloer.Admissible.DetOrientation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {D : (ℝ → FramePair A) → ℝ → FramePair A} {o o' : DetOrientation P D}
  {b c : Border (ℝ → FramePair A) (ℝ → FramePair A)}

/-- Each orientation is given by a framing. -/
theorem exists_isGivenBy (o : DetOrientation P D) : ∃ b, o.IsGivenBy b :=
  let ⟨b, h⟩ := Quot.exists_rep o
  ⟨b.1, b.2, h⟩

/-- A framing gives one orientation. -/
theorem existsUnique_isGivenBy (hb : IsFraming P D b) : ∃! o : DetOrientation P D, o.IsGivenBy b :=
  ⟨_, ⟨hb, rfl⟩, fun _ ⟨_, h⟩ => h.symm⟩

/-- The orientation that a framing gives is unique. -/
theorem IsGivenBy.eq (h : o.IsGivenBy b) (h' : o'.IsGivenBy b) : o = o' :=
  (existsUnique_isGivenBy h.1).unique h h'

variable {k : ℕ} {v : Fin k → ℝ → FramePair A}

/-- The determinant of the values of a border on `v` changes its sign with an equation. -/
theorem det_negRow (h : b.n = k) (v : Fin k → ℝ → FramePair A) (i₀ : Fin b.n) :
    (Matrix.of fun i j => (b.negRow i₀).Q (v j) (Fin.cast h.symm i)).det =
      -(Matrix.of fun i j => b.Q (v j) (Fin.cast h.symm i)).det := by
  let N := Matrix.of fun i j => b.Q (v j) (Fin.cast h.symm i)
  have e : (Matrix.of fun i j => (b.negRow i₀).Q (v j) (Fin.cast h.symm i)) =
      N.updateRow (Fin.cast h i₀) ((-1 : ℝ) • N (Fin.cast h i₀)) := by
    ext i j
    change Function.update (b.Q (v j)) i₀ (-b.Q (v j) i₀) (Fin.cast h.symm i) = _
    rcases eq_or_ne i (Fin.cast h i₀) with rfl | hi
    · exact (Function.update_self i₀ _ _).trans (by simp [N])
    · rw [Matrix.updateRow_ne hi, Function.update_of_ne fun e => hi (by rw [← e]; rfl)]
      rfl
  rw [e, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]

variable (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
  IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0))

include hD

/-- The framings of an orientation are those of relative sign one to one of them. -/
theorem isGivenBy_iff (hb : o.IsGivenBy b) :
    o.IsGivenBy c ↔ IsFraming P D c ∧ HasRelSign P D b c 1 := by
  obtain ⟨hb, rfl⟩ := hb
  refine ⟨fun ⟨hc, h⟩ => ⟨hc, ?_⟩, fun ⟨hc, h⟩ => ⟨hc, (Quot.sound h).symm⟩⟩
  have e : Equivalence fun b c : {b // IsFraming P D b} => HasRelSign P D b c 1 :=
    ⟨fun b => b.2.hasRelSign_self hD, fun h => h.symm hD, fun {b c e} h h' => by
      simpa using h.mul hD b.2 c.2 e.2 h'⟩
  exact (Equivalence.quot_mk_eq_iff e _ _).1 h.symm

/-- Framings of relative sign `-1` give different orientations. -/
theorem ne_of_hasRelSign (hb : o.IsGivenBy b) (hc : o'.IsGivenBy c) (h : HasRelSign P D b c (-1)) :
    o ≠ o' := by
  rintro rfl
  obtain ⟨ε, h, h'⟩ := (h.and ((isGivenBy_iff hD hb).1 hc).2).exists
  exact absurd (h.symm.trans h') (by decide)

/-- **There are two orientations** if there is a framing and relative signs are `1` or `-1`. -/
theorem card_eq_two (hb : IsFraming P D b) (hs : ∀ c, IsFraming P D c →
    HasRelSign P D b c 1 ∨ HasRelSign P D b c (-1)) : Nat.card (DetOrientation P D) = 2 := by
  obtain ⟨c, hc, h⟩ := hb.exists_hasRelSign_neg hD
  refine Nat.card_eq_two_iff.2 ⟨Quot.mk _ ⟨b, hb⟩, Quot.mk _ ⟨c, hc⟩,
    ne_of_hasRelSign hD ⟨hb, rfl⟩ ⟨hc, rfl⟩ (h.symm hD), eq_univ_of_forall fun o => ?_⟩
  obtain ⟨e, he⟩ := o.exists_isGivenBy
  obtain h' | h' := hs e he.1
  · exact .inl (he.eq ((isGivenBy_iff hD ⟨hb, rfl⟩).2 ⟨he.1, h'⟩))
  · refine .inr (he.eq ((isGivenBy_iff hD ⟨hc, rfl⟩).2 ⟨he.1, ?_⟩))
    simpa using h.mul hD hc hb he.1 h'

variable (hv : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j,
  (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
    extend P ε D (Submodule.Quotient.mk (v j)) = 0)

include hv

/-- **A basis of the kernel** gives one orientation. -/
theorem IsGivenByKernel.eq (h : o.IsGivenByKernel v) (h' : o'.IsGivenByKernel v) : o = o' := by
  obtain ⟨-, b, hb, hm, hn, hd⟩ := h
  obtain ⟨-, c, hc, hm', hn', hd'⟩ := h'
  have h := hasRelSign_of_det_pos hD hv hb.1 hc.1 hm hm' hn hn' hd hd'
  exact ((isGivenBy_iff hD hb).2 ⟨hc.1, h⟩).eq hc

/-- Combinations of solutions are solutions on the Sobolev spaces of all small weights. -/
theorem eventually_extend_eq_zero {l : ℕ} {v' : Fin l → ℝ → FramePair A}
    {L : Matrix (Fin k) (Fin l) ℝ} (hv' : ∀ j, v' j = ∑ i, L i j • v i) (j : Fin l) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (Submodule.Quotient.mk (v' j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
      extend P ε D (Submodule.Quotient.mk (v' j)) = 0 := by
  filter_upwards [hD, hv] with ε ⟨⟨E, hE, hl⟩, _⟩ hv
  rw [← hE] at hv ⊢
  have h : (∑ i, L i j • (⟨_, (hv i).1⟩ : E)).1 = Submodule.Quotient.mk (v' j) := by
    rw [hv' j, Submodule.coe_sum]
    exact ((map_sum (nullPaths A).mkQ _ _).trans (Finset.sum_congr rfl fun i _ =>
      map_smul _ _ _)).symm
  rw [← h]
  refine ⟨Subtype.prop _, (map_sum (hl.mk' _) _ _).trans (Finset.sum_eq_zero fun i _ => ?_)⟩
  rw [map_smul]
  exact (congrArg (L i j • ·) (hv i).2).trans (smul_zero _)

/-- The values of a framing on combinations of solutions. -/
theorem det_eq_mul (hb : IsFraming P D b) (hn : b.n = k) {v' : Fin k → ℝ → FramePair A}
    {L : Matrix (Fin k) (Fin k) ℝ} (hv' : ∀ j, v' j = ∑ i, L i j • v i) :
    (Matrix.of fun i j => b.Q (v' j) (Fin.cast hn.symm i)).det =
      (Matrix.of fun i j => b.Q (v j) (Fin.cast hn.symm i)).det * L.det := by
  obtain ⟨ε, ⟨⟨E, hE, -⟩, -⟩, h, hv⟩ := (hD.and (hb.2.and hv)).exists
  rw [← hE] at h hv
  let Q : E →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun := fun u => (classBorder b).Q u
      map_add' := fun u u' => h.2.2.1 u u.2 u' u'.2
      map_smul' := fun c u => h.2.2.2.1 c u u.2 }
  have h1 (j) : b.Q (v' j) = ∑ l, L l j • b.Q (v l) := by
    have h2 : (∑ l, L l j • (⟨_, (hv l).1⟩ : E)).1 =
        Submodule.Quotient.mk (v' j) := by
      rw [hv' j, Submodule.coe_sum]
      exact ((map_sum (nullPaths A).mkQ _ _).trans (Finset.sum_congr rfl fun l _ =>
        map_smul _ _ _)).symm
    have h3 := map_sum Q (fun l => L l j • (⟨_, (hv l).1⟩ : E)) Finset.univ
    simp only [map_smul] at h3
    rw [← hb.1.classBorder_mk, ← h2]
    exact h3.trans (Finset.sum_congr rfl fun l _ => congrArg (L l j • ·) (hb.1.classBorder_mk _))
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  simp [h1, Matrix.mul_apply, mul_comm]

/-- **Another basis of the kernel** gives the same orientation if and only if the change of bases
has positive determinant. -/
theorem IsGivenByKernel.iff_det_pos (h : o.IsGivenByKernel v) {v' : Fin k → ℝ → FramePair A}
    {L : Matrix (Fin k) (Fin k) ℝ} (hv' : ∀ j, v' j = ∑ i, L i j • v i)
    (h0 : ∀ j, v' j ∈ cylinderSections P ∧ D (v' j) = 0) : o.IsGivenByKernel v' ↔ 0 < L.det := by
  obtain ⟨-, b, hb, hm, hn, hd⟩ := h
  refine ⟨fun ⟨_, c, hc, hm', hn', hd'⟩ => ?_, fun h => ⟨fun j => ⟨(h0 j).1, (h0 j).2,
    eventually_extend_eq_zero hD hv hv' j⟩, b, hb, hm, hn, ?_⟩⟩
  · rw [det_eq_mul hD hv hc.1 hn' hv'] at hd'
    refine (pos_and_pos_or_neg_and_neg_of_mul_pos hd').resolve_right (fun h => ?_) |>.2
    have hk : k ≠ 0 := by
      rintro rfl
      exact zero_lt_one.not_gt (Matrix.det_isEmpty.symm.trans_lt h.1)
    let i : Fin c.n := ⟨0, by omega⟩
    have h1 := hasRelSign_of_det_pos hD hv hb.1 (hc.1.negRow i) hm hm' hn hn' hd
      ((neg_pos.2 h.1).trans_eq (det_negRow hn' v i).symm)
    obtain ⟨ε, h2, h3⟩ := ((h1.symm hD).and
      ((((isGivenBy_iff hD hb).1 hc).2.symm hD).negRow hD i)).exists
    exact absurd (h2.symm.trans h3) (by decide)
  · rw [det_eq_mul hD hv hb.1 hn hv']
    exact mul_pos hd h

end InstantonFloer.Admissible.DetOrientation
