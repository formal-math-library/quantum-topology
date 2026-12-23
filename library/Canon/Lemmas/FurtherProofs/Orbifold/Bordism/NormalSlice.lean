/-
Regular perturbations over a slice with normal solutions have data of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Orbits

/-!
# Data of instanton homology over a slice

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_floerSlice_of_isNormal`: data of instanton homology
  exist over a slice with a regular perturbation and regular solutions over the cylinder.
-/

open scoped Manifold Quaternion
open Set Module TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open OrbifoldSpace

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]

/-- The equation over the cylinder is regular. -/
private theorem isRegularUpTo (hN : N.term.IsRegular)
    (h : ∀ x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass,
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} 2) :
    N.cylinder.IsRegularUpTo N.perturbation 1 := by
  have h1 {k : ℤ} (hk : k ≤ 2) (x) :
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} k :=
    fun z hz L hL hF hd => h x z hz L hL hF (hd.trans hk)
  have hM : N.IsMorse := ⟨‹_›, N.term.finite_criticalClass hN, hN, fun s t => h1 zero_le_two _⟩
  refine ⟨fun k => ?_, N.isCylindricalAfter_family.isCylindrical, h1 one_le_two, fun k s t => ?_⟩
  · rcases k with k | k <;> exact hM
  · rcases k with k | k <;> exact h1 one_le_two _

omit [ConnectedSpace N.Slice] in
/-- The numbers of trajectories exist. -/
private theorem exists_isCount (hN : N.cylinder.IsRegularUpTo N.perturbation 1)
    (hS : ∀ t, ∃ S, N.IsClock S t) {o : N.Signs} (hi : ∀ x, (o x).IsInvariant) :
    ∃ n, (∀ s, n s s = 0) ∧ IsCount o n := by
  classical
  let e (a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) := range fun (τ θ : ℝ) => a (θ + τ)
  have he {a a'} (h : e a = e a') : ∃ τ : ℝ, a' = fun θ => a (θ + τ) := by
    obtain ⟨τ, hτ⟩ := h.ge ⟨0, funext fun θ => congrArg a' (add_zero θ)⟩
    exact ⟨τ, hτ.symm⟩
  obtain ⟨n, h⟩ : ∃ n, IsCount o n := by
    refine ⟨_, isCount finrank_euclideanSpace_fin hN hS hi (fun s => s.out_eq) (e := e)
      (R := fun s t O σ' => ∃ a σ, e a = O ∧ IsVelocitySign (o (limits s t)) a σ ∧
        σ' = -InstantonKnot.lineSign * σ) (fun s t a _ a' _ => ⟨he, fun ⟨τ, hτ⟩ => ?_⟩)
      fun s t a _ σ hσ σ' => ⟨?_, fun h => ⟨a, σ, rfl, hσ, h⟩⟩⟩
    · subst hτ
      refine ((add_left_surjective τ).range_comp fun (τ θ : ℝ) => a (θ + τ)).symm.trans ?_
      simp only [e, Function.comp_def, add_assoc, add_comm τ]
    · rintro ⟨a', σ₁, h1, h2, rfl⟩
      obtain ⟨τ, rfl⟩ := he h1
      rw [(h2.comp_add τ).eq hσ]
  have h1 {c} {f : (ℝ × N.Slice → PropertyP.FormSpace) → ℝ} {x y : ℤ} {s t : N.CriticalClass}
      (h : HasNumber o s t f ((x - y) * n s t)) (hc : s = t → x = y) :
      HasNumber o s t f ((x - y) * if s = t then c else n s t) := by
    split_ifs with hst
    · simpa only [hc hst, sub_self, zero_mul] using h
    · exact h
  refine ⟨fun s t => if s = t then 0 else n s t, fun s => if_pos rfl, fun hZ => ?_, fun hZ => ?_⟩
  · filter_upwards [h.outgoing hZ] with ρ h2 c hc R hR s t
    exact h1 (h2 c hc R hR s t) fun h => h ▸ rfl
  · filter_upwards [h.incoming hZ] with ρ h2 c hc R hR s t
    exact h1 (h2 c hc R hR s t) fun h => h ▸ rfl

variable {U : Opens (RegularPart (𝓡 3) N.Slice)} {o : Manifold.Orientation (𝓡 3) U}

/-- **Data of instanton homology** exist over a slice with a regular perturbation and regular
solutions over the cylinder.  The degrees and the signs may be prescribed. -/
theorem exists_floerSlice_of_isNormal (hJ : IsLocallyDouble (𝓡 3) N.Slice)
    (hN : N.term.IsSmoothTerm) (hr : N.term.IsRegular)
    (hR : ∀ x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass,
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} 2)
    (hT : ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
      SliceTerm.Detects 𝓣)
    (hc : ∀ s, ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s) {u : N.UnitForm}
    (hu : u.IsSmooth) {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0)))
    {o : N.Signs} (ho : ∃ σ, N.IsNormal u o σ) (hod : IsCoherent d o) :
    ∃ M : FloerSlice, (⟨M.datum, M.unitForm, M.degree, M.signs⟩ : Σ N : SliceDatum (𝓡 3),
      N.UnitForm × (N.CriticalClass → ZMod 2) × N.Signs) = ⟨N, u, d, o⟩ := by
  obtain ⟨n, hn, hn'⟩ := exists_isCount (isRegularUpTo hr hR)
    (fun s => (hc s).imp fun _ h => h.2) (QuaternionBundle.Ends.IsCoherent.isInvariant hod)
  exact ⟨{
    datum := N
    isLocallyDouble := hJ
    isSmoothTerm_term := hN
    isRegular := hr
    isRegularTo := hR
    exists_isSmoothTerm_detects := hT
    exists_isSmoothTerm_isClock := hc
    unitForm := u
    isSmooth_unitForm := hu
    degree := d
    hasParity_cylinder := hd
    signs := o
    isNormal := ho
    isCoherent := hod
    differential := n
    differential_self := hn
    isCount := hn' }, rfl⟩

end FurtherProofs.Orbifold.SliceDatum
