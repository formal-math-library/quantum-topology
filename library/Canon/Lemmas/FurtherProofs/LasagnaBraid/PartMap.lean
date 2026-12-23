/-
Chain maps between parts of complexes cut out by sets of states.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.PairFiltration

/-!
# Maps of parts

A set of states cuts a part out of a complex, with the differential cut down to it.  A chain map
cuts down to a map of parts when between two states of the parts no path of one of its components
and one step leaves the parts.  Maps of parts and their homotopies compose, so a homotopy between
the parts of one stretch gives one between composites with maps before and after it.

* `FurtherProofs.LasagnaBraid.PartMap`: maps of parts, `PartMap.cut`, `PartMap.comp`.
* `FurtherProofs.LasagnaBraid.PartMap.IsHomotopic`: homotopy inside the parts, with `refl`,
  `symm`, `trans`, `zsmul`, `comp_left`, `comp_right`.
* `FurtherProofs.LasagnaBraid.PartMap.isHomotopic_iff`: on whole complexes it is homotopy.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' D'' : DrawnDiagram} {P : Set D.State} {P' : Set D'.State}
  {P'' : Set D''.State} {d d' : ℤ} {i i' : ℤ}

/-- Cutting down twice is cutting down once. -/
theorem gate_gate (x : D.Chain N ℤ i) : gate D P i (gate D P i x) = gate D P i x := by
  classical
  funext r
  rw [gate_apply, gate_apply]
  split_ifs <;> rfl

/-- All states: nothing is cut. -/
theorem gate_univ : gate (N := N) D Set.univ i = LinearMap.id := by
  classical
  exact LinearMap.ext fun x => funext fun r => by
    rw [gate_apply, if_pos (Set.mem_univ _), LinearMap.id_apply]

/-- The part outside a set. -/
theorem isSupported_sub_gate (P : Set D.State) :
    IsSupported (LinearMap.id - gate (N := N) D P i) fun r s => r = s ∧ r ∉ P := by
  classical
  intro r s x hn
  rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.id_apply, gate_apply]
  split_ifs with hs
  · exact sub_self _
  · rw [sub_zero, Pi.single_eq_of_ne fun e => hn ⟨by rw [e], by rw [← e]; exact hs⟩]

/-- A map of the parts: it lives between them and commutes with the differentials cut down. -/
structure PartMap (N : ℕ) (D D' : DrawnDiagram) (P : Set D.State) (P' : Set D'.State) (d : ℤ) where
  /-- The map in each homological degree. -/
  toFun : ∀ i, D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i
  gate_comp : ∀ i, (gate D' P' i).comp (toFun i) = toFun i
  comp_gate : ∀ i, (toFun i).comp (gate D P i) = toFun i
  comm : ∀ i i', (gate D' P' i').comp ((D'.differential N ℤ i i').comp (toFun i)) =
    (toFun i').comp ((D.differential N ℤ i i').comp (gate D P i))
  shifts : ∀ i j, ∀ x ∈ D.chainPart N ℤ i j, toFun i x ∈ D'.chainPart N ℤ i (j + d)

namespace PartMap

theorem gate_comp_apply (f : PartMap N D D' P P' d) (x : D.Chain N ℤ i) :
    gate D' P' i (f.toFun i x) = f.toFun i x :=
  LinearMap.congr_fun (f.gate_comp i) x

theorem comp_gate_apply (f : PartMap N D D' P P' d) (x : D.Chain N ℤ i) :
    f.toFun i (gate D P i x) = f.toFun i x :=
  LinearMap.congr_fun (f.comp_gate i) x

theorem comm_apply (f : PartMap N D D' P P' d) (x : D.Chain N ℤ i) :
    gate D' P' i' (D'.differential N ℤ i i' (f.toFun i x)) =
      f.toFun i' (D.differential N ℤ i i' (gate D P i x)) :=
  LinearMap.congr_fun (f.comm i i') x

/-- A chain map cut down to parts that no path of a component and a step leaves. -/
def cut (f : GradedChainMap N D D' d) (P : Set D.State) (P' : Set D'.State)
    (hfst : ∀ r ∈ P, ∀ s, f.component r s ≠ 0 → ∀ c, ∀ t ∈ P', D'.IsStepAt c s t → s ∈ P')
    (hsnd : ∀ r ∈ P, ∀ c s, D.IsStepAt c r s → ∀ t ∈ P', f.component s t ≠ 0 → s ∈ P) :
    PartMap N D D' P P' d where
  toFun i := (gate D' P' i).comp ((f.toFun i).comp (gate D P i))
  gate_comp i := LinearMap.ext fun x => gate_gate _
  comp_gate i := LinearMap.ext fun x => by simp only [LinearMap.comp_apply, gate_gate]
  comm i i' := by
    have h1 := ((isSupported_gate (N := N) (i := i') P').comp
      ((isSupported_differential (N := N) (D := D') (i := i) (i' := i')).comp
        ((isSupported_sub_gate P').comp ((isSupported_toFun f (R := fun r s => f.component r s ≠ 0)
          fun _ _ h => h).comp (isSupported_gate P))))).eq_zero (by
      rintro r t ⟨t', ⟨s', ⟨s, ⟨r', ⟨rfl, hr⟩, hrs⟩, rfl, hs⟩, c, hc⟩, rfl, ht⟩
      exact hs (hfst r hr s hrs c t' ht hc))
    have h2 := ((isSupported_gate (N := N) (i := i') P').comp
      ((isSupported_toFun f (R := fun r s => f.component r s ≠ 0) fun _ _ h => h).comp
        ((isSupported_sub_gate P).comp ((isSupported_differential (N := N) (D := D) (i := i)
          (i' := i')).comp (isSupported_gate P))))).eq_zero (by
      rintro r t ⟨t', ⟨s', ⟨s, ⟨r', ⟨rfl, hr⟩, c, hc⟩, rfl, hs⟩, hst⟩, rfl, ht⟩
      exact hs (hsnd r hr c s hc t' ht hst))
    refine LinearMap.ext fun x => ?_
    have e1 := LinearMap.congr_fun h1 x
    have e2 := LinearMap.congr_fun h2 x
    have ef := fun y => LinearMap.congr_fun (f.comm i i') y
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      LinearMap.zero_apply, sub_eq_zero] at e1 e2 ef ⊢
    rw [← e1, ef, e2]
  shifts i j x hx := gate_mem (f.shifts i j _ (gate_mem hx))

/-- A cut is the map between the gates. -/
theorem cut_toFun (f : GradedChainMap N D D' d) (hfst hsnd) (i : ℤ) :
    (cut f P P' hfst hsnd).toFun i = (gate D' P' i).comp ((f.toFun i).comp (gate D P i)) :=
  rfl

/-- Maps of parts compose. -/
def comp (f : PartMap N D D' P P' d) (g : PartMap N D' D'' P' P'' d') :
    PartMap N D D'' P P'' (d + d') where
  toFun i := (g.toFun i).comp (f.toFun i)
  gate_comp i := by rw [← LinearMap.comp_assoc, g.gate_comp]
  comp_gate i := by rw [LinearMap.comp_assoc, f.comp_gate]
  comm i i' := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply]
    rw [comm_apply g, gate_comp_apply f, ← comp_gate_apply g, comm_apply f]
  shifts i j x hx := by
    rw [← add_assoc]
    exact g.shifts i _ _ (f.shifts i j x hx)

theorem comp_toFun (f : PartMap N D D' P P' d) (g : PartMap N D' D'' P' P'' d') (i : ℤ) :
    (f.comp g).toFun i = (g.toFun i).comp (f.toFun i) :=
  rfl

/-- An integer multiple of a map of parts. -/
def zsmul (z : ℤ) (f : PartMap N D D' P P' d) : PartMap N D D' P P' d where
  toFun i := z • f.toFun i
  gate_comp i := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, gate_comp_apply]
  comp_gate i := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, comp_gate_apply]
  comm i i' := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_zsmul, comm_apply]
  shifts i j x hx := by
    simpa only [LinearMap.smul_apply] using zsmul_mem (f.shifts i j x hx) z

theorem zsmul_toFun (z : ℤ) (f : PartMap N D D' P P' d) (i : ℤ) :
    (zsmul z f).toFun i = z • f.toFun i :=
  rfl

/-- Two maps of parts differ by a homotopy inside the parts. -/
def IsHomotopic (f g : PartMap N D D' P P' d) : Prop :=
  ∃ h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i',
    (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
    (∀ i i' x, gate D' P' i' (h i i' (gate D P i x)) = h i i' x) ∧
    (∀ i i' j, ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D'.chainPart N ℤ i' (j + d)) ∧
    ∀ i x, g.toFun i x - f.toFun i x =
      gate D' P' i (D'.differential N ℤ (i - 1) i (h i (i - 1) x)) +
        h (i + 1) i (D.differential N ℤ i (i + 1) (gate D P i x))

theorem IsHomotopic.of_eq {f g : PartMap N D D' P P' d} (e : ∀ i, f.toFun i = g.toFun i) :
    IsHomotopic f g :=
  ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => by simp, fun _ _ _ _ _ => zero_mem _,
    fun i x => by simp [e i]⟩

theorem IsHomotopic.refl (f : PartMap N D D' P P' d) : IsHomotopic f f :=
  .of_eq fun _ => rfl

theorem IsHomotopic.symm {f g : PartMap N D D' P P' d} (e : IsHomotopic f g) :
    IsHomotopic g f := by
  obtain ⟨h, h0, hg, hs, he⟩ := e
  refine ⟨fun i i' => -h i i', fun i i' hi => by simp [h0 i i' hi], fun i i' x => ?_,
    fun i i' j x hx => neg_mem (hs i i' j x hx), fun i x => ?_⟩
  · simp only [LinearMap.neg_apply, map_neg, hg]
  · simp only [LinearMap.neg_apply, map_neg, ← neg_add, ← he, neg_sub]

theorem IsHomotopic.trans {f g e : PartMap N D D' P P' d} (a : IsHomotopic f g)
    (b : IsHomotopic g e) : IsHomotopic f e := by
  obtain ⟨h, h0, hg, hs, he⟩ := a
  obtain ⟨h', h0', hg', hs', he'⟩ := b
  refine ⟨fun i i' => h i i' + h' i i', fun i i' hi => by simp [h0 i i' hi, h0' i i' hi],
    fun i i' x => ?_, fun i i' j x hx => add_mem (hs i i' j x hx) (hs' i i' j x hx),
    fun i x => ?_⟩
  · simp only [LinearMap.add_apply, map_add, hg, hg']
  · rw [← sub_add_sub_cancel (e.toFun i x) (g.toFun i x) (f.toFun i x), he, he']
    simp only [LinearMap.add_apply, map_add]
    abel

theorem IsHomotopic.zsmul {f g : PartMap N D D' P P' d} (e : IsHomotopic f g) (z : ℤ) :
    IsHomotopic (PartMap.zsmul z f) (PartMap.zsmul z g) := by
  obtain ⟨h, h0, hg, hs, he⟩ := e
  refine ⟨fun i i' => z • h i i', fun i i' hi => by simp [h0 i i' hi], fun i i' x => ?_,
    fun i i' j x hx => ?_, fun i x => ?_⟩
  · simp only [LinearMap.smul_apply, map_zsmul, hg]
  · simpa only [LinearMap.smul_apply] using zsmul_mem (hs i i' j x hx) z
  · simp only [zsmul_toFun, LinearMap.smul_apply, map_zsmul, ← smul_sub, ← smul_add, he]

/-- A map before homotopic maps. -/
theorem IsHomotopic.comp_left {g g' : PartMap N D' D'' P' P'' d'} (f : PartMap N D D' P P' d)
    (e : IsHomotopic g g') : IsHomotopic (f.comp g) (f.comp g') := by
  obtain ⟨h, h0, hg, hs, he⟩ := e
  have hgr : ∀ i i' y, h i i' (gate D' P' i y) = h i i' y := fun i i' y => by
    rw [← hg i i' (gate D' P' i y), gate_gate, hg]
  refine ⟨fun i i' => (h i i').comp (f.toFun i), fun i i' hi => by simp [h0 i i' hi],
    fun i i' x => ?_, fun i i' j x hx => ?_, fun i x => ?_⟩
  · simp only [LinearMap.comp_apply, comp_gate_apply]
    rw [← hg i i' (f.toFun i x), gate_gate]
  · rw [← add_assoc]
    exact hs i i' _ _ (f.shifts i j x hx)
  · simp only [comp_toFun, LinearMap.comp_apply]
    rw [he, gate_comp_apply, ← comm_apply f, hgr]

/-- A map after homotopic maps. -/
theorem IsHomotopic.comp_right {f f' : PartMap N D D' P P' d} (e : IsHomotopic f f')
    (g : PartMap N D' D'' P' P'' d') : IsHomotopic (f.comp g) (f'.comp g) := by
  obtain ⟨h, h0, hg, hs, he⟩ := e
  have hgl : ∀ i i' y, gate D' P' i' (h i i' y) = h i i' y := fun i i' y => by
    rw [← hg i i' y, gate_gate]
  refine ⟨fun i i' => (g.toFun i').comp (h i i'), fun i i' hi => by simp [h0 i i' hi],
    fun i i' x => ?_, fun i i' j x hx => ?_, fun i x => ?_⟩
  · simp only [LinearMap.comp_apply, gate_comp_apply]
    rw [show h i i' (gate D P i x) = h i i' x by rw [← hg i i' (gate D P i x), gate_gate, hg]]
  · rw [← add_assoc]
    exact g.shifts i' _ _ (hs i i' j x hx)
  · simp only [comp_toFun, LinearMap.comp_apply]
    rw [← map_sub, he, map_add, comp_gate_apply, comm_apply g, hgl]

/-- Between whole complexes a map of parts is a chain map. -/
def toChainMap (f : PartMap N D D' Set.univ Set.univ d) : GradedChainMap N D D' d where
  toFun := f.toFun
  comm i i' := by simpa only [gate_univ, LinearMap.id_comp, LinearMap.comp_id] using f.comm i i'
  shifts := f.shifts

/-- Between whole complexes homotopy of parts is homotopy. -/
theorem isHomotopic_iff {f g : PartMap N D D' Set.univ Set.univ d} :
    IsHomotopic f g ↔ FoamKom.IsHomotopic f.toChainMap g.toChainMap := by
  constructor
  · rintro ⟨h, h0, -, hs, he⟩
    exact ⟨rfl, h, h0, hs, fun i => LinearMap.ext fun x => by
      simpa only [toChainMap, gate_univ, LinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.comp_apply] using he i x⟩
  · rintro ⟨-, h, h0, hs, he⟩
    exact ⟨h, h0, fun i i' x => by simp only [gate_univ, LinearMap.id_apply], hs, fun i x => by
      simpa only [toChainMap, gate_univ, LinearMap.id_apply, LinearMap.sub_apply,
        LinearMap.add_apply, LinearMap.comp_apply] using LinearMap.congr_fun (he i) x⟩

end PartMap

end FurtherProofs.LasagnaBraid
