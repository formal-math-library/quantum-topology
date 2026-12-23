/-
Lemmas only: a diagram recording a curve presents the links of which it has the class.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.CurveClass
import Canon.Lemmas.FloerLinks.Detection.LatticeLink.Presents

/-!
# The class of a curve and its diagrams

Every grid diagram that records a lattice curve in the class of a link presents the link
(`FloerLinks.Detection.HasCurveClass.presents`).  As tongues keep the class, so do the diagrams
at the ends of tongue paths.
-/

open scoped Manifold
open Grid Grid.Cubical PolyLink

namespace FloerLinks.Detection

/-- Turning a list of a function shifts the function. -/
theorem ofFn_isRotated_add {α : Type*} {m : ℕ} (u : Fin (m + 1) → α) (c : Fin (m + 1)) :
    List.ofFn u ~r List.ofFn fun r => u (r + c) :=
  ⟨c, List.ext_getElem (by simp) fun r h₁ h₂ => by
    simp only [List.getElem_rotate, List.getElem_ofFn, List.length_ofFn]
    congr 1⟩

/-- **A diagram recording a curve presents the links of which the curve has the class.** -/
theorem HasCurveClass.presents {n l : ℕ} {G : Grid.Diagram n} {cols rows : Fin n → Vertex}
    {S : Finset Vertex} {next : Equiv.Perm Vertex} {L : Knot.Link 𝓘(ℝ, R3) R3 l}
    (hc : HasCurveClass S next L) (h : Records G cols rows S next) (hcv : IsCurve S next) :
    G.Presents L.toSphere := by
  obtain ⟨m, u, hu, hinj, hadj, hm, hS, hnext, hL⟩ := hc.exists_nearIso
  have hiter : ∀ k c (q : ℕ), next^[q] (u k c) = u k (c + (Fin.ofNat (m k + 1) q)) := by
    intro k c q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply', ih, hnext, add_assoc]
      congr 2
      apply Fin.ext
      simp [Fin.val_add]
  have hsame : ∀ k c v, next.SameCycle (u k c) v → ∃ r, u k r = v := fun k c v hv => by
    obtain ⟨z, hz⟩ := hv
    have hfix : next^[m k + 1] (u k c) = u k c := by
      rw [hiter]
      congr 1
      apply Fin.ext
      simp
    refine ⟨c + Fin.ofNat (m k + 1) (z % ((m k + 1 : ℕ) : ℤ)).toNat, ?_⟩
    rw [← hiter, ← Equiv.Perm.coe_pow, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ← hz]
    have hfix' : Function.IsFixedPt (⇑(next ^ ((m k + 1 : ℕ) : ℤ))) (u k c) := by
      rw [zpow_natCast, Equiv.Perm.coe_pow]
      exact hfix
    conv_rhs => rw [← Int.emod_add_mul_ediv z ((m k + 1 : ℕ) : ℤ), zpow_add, zpow_mul,
      Equiv.Perm.mul_apply, (hfix'.perm_zpow (z / ((m k + 1 : ℕ) : ℤ))).eq]
  obtain ⟨start, j, hstart, hj⟩ := LatticeLink.exists_start h hcv (v₀ := fun k => u k 0)
    (fun k => (hS _).2 ⟨k, 0, rfl⟩)
    (fun k k' e => by
      obtain ⟨r, hr⟩ := hsame k 0 _ e
      exact hu k k' r 0 hr)
    (fun v hv => by
      obtain ⟨k, r, rfl⟩ := (hS v).1 hv
      refine ⟨k, ⟨((r : ℕ) : ℤ), ?_⟩⟩
      rw [zpow_natCast, Equiv.Perm.coe_pow, hiter]
      simp [Fin.ofNat, Nat.mod_eq_of_lt r.2])
  have hcol : ∀ k (r : Fin (m k + 1)), next^[(r : ℕ)] (cols (start k)) =
      u k (r + Fin.ofNat (m k + 1) (j k)) := fun k r => by
    rw [← hj k, hiter, hiter, zero_add, add_comm]
    congr 2
    simp [Fin.ofNat, Nat.mod_eq_of_lt r.2]
  have hper : ∀ k, m k + 1 = 2 * Function.minimalPeriod G.next (start k) := fun k => by
    rw [← LatticeLink.minimalPeriod_cols h hcv]
    refine (Nat.dvd_antisymm ?_ ?_).symm
    · refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
      show next^[m k + 1] (cols (start k)) = cols (start k)
      rw [← hj k, hiter, hiter]
      congr 1
      apply Fin.ext
      simp
    · set M := Function.minimalPeriod next (cols (start k))
      have hM : next^[M] (cols (start k)) = cols (start k) := Function.iterate_minimalPeriod
      rw [← hj k, hiter, hiter, add_assoc] at hM
      have := congrArg Fin.val (add_left_cancel (a := (0 : Fin (m k + 1))) (hinj k hM))
      simp [Fin.val_add] at this
      exact Nat.dvd_of_mod_eq_zero (by
        have e := Nat.ModEq.add_left_cancel' (j k) (show j k + M ≡ j k + 0 [MOD m k + 1] by
          simpa [Nat.ModEq] using this)
        simpa [Nat.ModEq] using e)
  refine ⟨start, LatticeLink.presentsAt_toSphere_of_nearIso h hcv hstart hper ?_⟩
  simp only [hcol]
  have hinj' : ∀ k, Function.Injective
      fun r => latticePoint (u k (r + Fin.ofNat (m k + 1) (j k))) :=
    fun k => latticePoint_injective.comp ((hinj k).comp (add_left_injective _))
  have hrot : ∀ k, (List.ofFn fun r => latticePoint (u k r)) ~r
      List.ofFn fun r => latticePoint (u k (r + Fin.ofNat (m k + 1) (j k))) := fun k =>
    ofFn_isRotated_add _ _
  have hP : IsLatticeLink fun k => List.ofFn fun r => u k (r + Fin.ofNat (m k + 1) (j k)) := by
    refine ⟨fun k => by simpa using hm k,
      fun k => List.nodup_ofFn.2 ((hinj k).comp (add_left_injective _)),
      fun k k' hkk v hv hv' => ?_, fun k e he => ?_⟩
    · obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hv
      obtain ⟨r', hr'⟩ := List.mem_ofFn.1 hv'
      exact hkk (hu _ _ _ _ hr'.symm)
    · have := List.mem_map_of_mem (f := Prod.map latticePoint latticePoint) he
      rw [← edgeList_map_latticePoint, List.map_ofFn, Knot.edgeList_ofFn', List.mem_ofFn] at this
      obtain ⟨r, hr⟩ := this
      simp only [Prod.map, Function.comp_apply, Prod.mk.injEq] at hr
      rw [← latticePoint_injective hr.1, ← latticePoint_injective hr.2, add_right_comm]
      exact hadj k _
  have e : latticeLink (fun k => List.ofFn fun r => u k (r + Fin.ofNat (m k + 1) (j k))) =
      fun k => List.ofFn fun r => latticePoint (u k (r + Fin.ofNat (m k + 1) (j k))) :=
    funext fun k => List.map_ofFn
  exact nearIso_of_isRoundedBy hinj' (e ▸ hP.embedded)
    ((Knot.isRoundedBy_ofFn (v := fun k r => latticePoint (u k r))
      (fun k => latticePoint_injective.comp (hinj k)) hL).of_isRotated hrot)

end FloerLinks.Detection
