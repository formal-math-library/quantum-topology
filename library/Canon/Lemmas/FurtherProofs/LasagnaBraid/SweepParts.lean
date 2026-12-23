/-
The parts of the maps of a sweep through its pair of crossings, and their proportions.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.PartMap
import Canon.Lemmas.FurtherProofs.LasagnaBraid.TwinMaps

/-!
# The parts of a sweep

A map that does not lower the moving crossing and keeps the waiting one, with their signs, cuts
down to the states where both carry one choice, and composites cut down to composites.  So do maps
born balanced at the pair and maps read balanced there.  When along a sweep and the opposite
sweep each of these parts is proportional to its twin, the web parts of the whole sweeps are.

* `FurtherProofs.LasagnaBraid.IsPairMonotone`: such maps, with `cut` and `comp`.
* `FurtherProofs.LasagnaBraid.cutBorn`, `cutRead`: the parts at a birth and at a death.
* `FurtherProofs.LasagnaBraid.IsProportional`: proportional parts, with `comp`.
* `FurtherProofs.LasagnaBraid.HasTwinParts`: representatives of twin maps, with `comp`.
* `FurtherProofs.LasagnaBraid.exists_proportional_of_sweep`: **the parts of whole sweeps**.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' D'' E E' E'' : DrawnDiagram} {x y : Fin D.numCrossings}
  {x' y' : Fin D'.numCrossings} {x'' y'' : Fin D''.numCrossings} {b : ℕ} {i : ℤ}

/-- No step lowers the degree of a crossing. -/
theorem crossingDegree_le_of_step {c e : Fin D.numCrossings} {r r' : D.State}
    (h : D.IsStepAt c r r') : crossingDegree D e r ≤ crossingDegree D e r' := by
  rcases eq_or_ne e c with rfl | he
  · linarith [crossingDegree_of_step h]
  · exact (crossingDegree_of_step_ne h he).ge

/-- Crossings of one sign have one degree exactly at one choice. -/
theorem crossingDegree_eq_iff (hs : D'.crossingSign x' = D.crossingSign x) {r : D.State}
    {s : D'.State} : crossingDegree D' x' s = crossingDegree D x r ↔ (s x' : ℕ) = r x := by
  simp only [crossingDegree, DrawnDiagram.crossingSign] at hs ⊢
  split_ifs at hs ⊢ <;> omega

/-- A map that keeps the signs of a moving and a waiting crossing, does not lower the degree at
the moving one and keeps that at the waiting one. -/
structure IsPairMonotone (x y : Fin D.numCrossings) (x' y' : Fin D'.numCrossings)
    (g : GradedChainMap N D D' 0) : Prop where
  sign_moving : D'.crossingSign x' = D.crossingSign x
  sign_waiting : D'.crossingSign y' = D.crossingSign y
  monotone : IsMonotone (crossingDegree D x) (crossingDegree D' x') g.component
  keep : ∀ r s, g.component r s ≠ 0 → crossingDegree D' y' s = crossingDegree D y r

namespace IsPairMonotone

variable {g : GradedChainMap N D D' 0} {g' : GradedChainMap N D' D'' 0}
  {k : GradedChainMap N D D'' 0}

theorem mem_of_component_of_step (h : IsPairMonotone x y x' y' g) {r : D.State}
    (hr : r ∈ pairStates D x y b) {s : D'.State} (hs : g.component r s ≠ 0)
    (c : Fin D'.numCrossings) (t : D'.State) (ht : t ∈ pairStates D' x' y' b)
    (hst : D'.IsStepAt c s t) : s ∈ pairStates D' x' y' b := by
  have h1 := (crossingDegree_eq_iff h.sign_moving (r := r) (s := t)).2 (ht.1.trans hr.1.symm)
  have h2 := h.monotone.le hs
  have h3 := crossingDegree_le_of_step (e := x') hst
  exact ⟨((crossingDegree_eq_iff h.sign_moving).1 (by omega)).trans hr.1,
    ((crossingDegree_eq_iff h.sign_waiting).1 (h.keep r s hs)).trans hr.2⟩

theorem mem_of_step_of_component (h : IsPairMonotone x y x' y' g) {r : D.State}
    (hr : r ∈ pairStates D x y b) (c : Fin D.numCrossings) (s : D.State)
    (hrs : D.IsStepAt c r s) (t : D'.State) (ht : t ∈ pairStates D' x' y' b)
    (hst : g.component s t ≠ 0) : s ∈ pairStates D x y b := by
  have h1 := (crossingDegree_eq_iff h.sign_moving (r := r) (s := t)).2 (ht.1.trans hr.1.symm)
  have h2 := h.monotone.le hst
  have h3 := crossingDegree_le_of_step (e := x) hrs
  exact ⟨((crossingDegree_eq_iff h.sign_moving).1 (by omega)).symm.trans ht.1,
    ((crossingDegree_eq_iff h.sign_waiting).1 (h.keep s t hst)).symm.trans ht.2⟩

/-- The part of such a map at one choice of the pair. -/
def cut (h : IsPairMonotone x y x' y' g) (b : ℕ) :
    PartMap N D D' (pairStates D x y b) (pairStates D' x' y' b) 0 :=
  PartMap.cut g _ _ (fun _ hr _ hs => fun c t ht => h.mem_of_component_of_step hr hs c t ht)
    fun _ hr c s hrs t ht => h.mem_of_step_of_component hr c s hrs t ht

theorem cut_toFun (h : IsPairMonotone x y x' y' g) (i : ℤ) :
    (h.cut b).toFun i = (gate D' (pairStates D' x' y' b) i).comp
      ((g.toFun i).comp (gate D (pairStates D x y b) i)) :=
  rfl

/-- Such maps compose. -/
theorem comp (h : IsPairMonotone x y x' y' g) (h' : IsPairMonotone x' y' x'' y'' g')
    (hk : ∀ i, k.toFun i = (g'.toFun i).comp (g.toFun i)) : IsPairMonotone x y x'' y'' k where
  sign_moving := h'.sign_moving.trans h.sign_moving
  sign_waiting := h'.sign_waiting.trans h.sign_waiting
  monotone := component_of_comp g g' k hk ▸ h'.monotone.matrixComp h.monotone
  keep r t hrt := by
    rw [component_of_comp g g' k hk] at hrt
    obtain ⟨s, hs, hst⟩ := exists_of_matrixComp_ne_zero hrt
    rw [h'.keep s t hst, h.keep r s hs]

end IsPairMonotone

/-- A set that holds the middle of every path of two components between two sets may be cut at. -/
theorem gate_comp_of_middle {d d' : ℤ} (f : GradedChainMap N D D' d)
    (g : GradedChainMap N D' D'' d') {P : Set D.State} {P' : Set D'.State} {P'' : Set D''.State}
    (h : ∀ r ∈ P, ∀ s, f.component r s ≠ 0 → ∀ t ∈ P'', g.component s t ≠ 0 → s ∈ P')
    (i : ℤ) (z : D.Chain N ℤ i) :
    gate D'' P'' i (g.toFun i (gate D' P' i (f.toFun i (gate D P i z)))) =
      gate D'' P'' i (g.toFun i (f.toFun i (gate D P i z))) := by
  have e := LinearMap.congr_fun (((isSupported_gate (N := N) (i := i) P'').comp
    ((isSupported_toFun g (R := fun s t => g.component s t ≠ 0) fun _ _ h => h).comp
      ((isSupported_sub_gate P').comp ((isSupported_toFun f (R := fun r s => f.component r s ≠ 0)
        fun _ _ h => h).comp (isSupported_gate P))))).eq_zero (by
      rintro r t ⟨t', ⟨s', ⟨s, ⟨r', ⟨rfl, hr⟩, hrs⟩, rfl, hs⟩, hst⟩, rfl, ht⟩
      exact hs (h r hr s hrs t' ht hst))) z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    LinearMap.zero_apply, sub_eq_zero] at e
  exact e.symm

/-- **The part of a composite is the composite of the parts.** -/
theorem IsPairMonotone.cut_comp {g : GradedChainMap N D D' 0} {g' : GradedChainMap N D' D'' 0}
    {k : GradedChainMap N D D'' 0} (h : IsPairMonotone x y x' y' g)
    (h' : IsPairMonotone x' y' x'' y'' g')
    (hk : ∀ i, k.toFun i = (g'.toFun i).comp (g.toFun i)) (b : ℕ) (i : ℤ) :
    ((h.comp h' hk).cut b).toFun i = ((h.cut b).comp (h'.cut b)).toFun i := by
  refine LinearMap.ext fun z => ?_
  simp only [IsPairMonotone.cut_toFun, PartMap.comp_toFun, LinearMap.comp_apply, gate_gate, hk]
  refine (gate_comp_of_middle g g' (fun r hr s hs t ht hst => ?_) i z).symm
  have h1 := (crossingDegree_eq_iff (h'.sign_moving.trans h.sign_moving) (r := r) (s := t)).2
    (ht.1.trans hr.1.symm)
  have h2 := h.monotone.le hs
  have h3 := h'.monotone.le hst
  exact ⟨((crossingDegree_eq_iff h.sign_moving).1 (by omega)).trans hr.1,
    ((crossingDegree_eq_iff h.sign_waiting).1 (h.keep r s hs)).trans hr.2⟩

/-- The part at one choice of a map born balanced. -/
def cutBorn {f : GradedChainMap N E D 0} (hne : x ≠ y)
    (hf : ∀ r s, f.component r s ≠ 0 → pairDegree D x y s = 0)
    (hD : ∀ r ∈ pairStates D x y b, pairDegree D x y r = 0) :
    PartMap N E D Set.univ (pairStates D x y b) 0 :=
  PartMap.cut f _ _ (fun r _ s hs c t ht hst => by
      obtain ⟨hx, hy⟩ := choice_eq_of_step hne hst (hf r s hs) (hD t ht)
      exact ⟨hx.symm.trans ht.1, hy.symm.trans ht.2⟩)
    fun _ _ _ _ _ _ _ _ => Set.mem_univ _

/-- The part at one choice of a map read balanced. -/
def cutRead {f : GradedChainMap N D E 0} (hne : x ≠ y)
    (hf : ∀ s r, f.component s r ≠ 0 → pairDegree D x y s = 0)
    (hD : ∀ r ∈ pairStates D x y b, pairDegree D x y r = 0) :
    PartMap N D E (pairStates D x y b) Set.univ 0 :=
  PartMap.cut f _ _ (fun _ _ _ _ _ _ _ _ => Set.mem_univ _) fun r hr c s hrs t _ hst => by
    obtain ⟨hx, hy⟩ := choice_eq_of_step hne hrs (hD r hr) (hf s t hst)
    exact ⟨hx.trans hr.1, hy.trans hr.2⟩

/-- At equal choices a pair of opposite signs is balanced. -/
theorem pairDegree_eq_zero (h : D.crossingSign x = -D.crossingSign y) {r : D.State}
    (hr : r ∈ pairStates D x y b) : pairDegree D x y r = 0 := by
  simp only [pairDegree, crossingDegree, hr.1, hr.2, h]
  ring

variable {P : Set D.State} {P' : Set D'.State} {P'' : Set D''.State} {Q : Set E.State}
  {Q' : Set E'.State} {Q'' : Set E''.State}

/-- The whole of a complex, as a map of parts. -/
def wholePart (N : ℕ) (D : DrawnDiagram) : PartMap N D D Set.univ Set.univ 0 :=
  PartMap.cut (FoamKom.identity N D) _ _ (fun _ _ _ _ _ _ _ _ => Set.mem_univ _)
    fun _ _ _ _ _ _ _ _ => Set.mem_univ _

theorem wholePart_toFun (D : DrawnDiagram) (i : ℤ) :
    (wholePart N D).toFun i = LinearMap.id := by
  simp [wholePart, PartMap.cut_toFun, gate_univ, FoamKom.identity]

/-- Between the parts matched by `ι` and `ι'` the second map is, up to a homotopy inside the
parts, a multiple of the first. -/
def IsProportional (ι : PartMap N D E P Q 0) (ι' : PartMap N D' E' P' Q' 0)
    (u : PartMap N D D' P P' 0) (v : PartMap N E E' Q Q' 0) : Prop :=
  ∃ z : ℤ, PartMap.IsHomotopic (PartMap.zsmul z (u.comp ι')) (ι.comp v)

/-- **Proportions compose.** -/
theorem IsProportional.comp {ι : PartMap N D E P Q 0} {ι' : PartMap N D' E' P' Q' 0}
    {ι'' : PartMap N D'' E'' P'' Q'' 0} {u : PartMap N D D' P P' 0} {v : PartMap N E E' Q Q' 0}
    {u' : PartMap N D' D'' P' P'' 0} {v' : PartMap N E' E'' Q' Q'' 0}
    (h : IsProportional ι ι' u v) (h' : IsProportional ι' ι'' u' v') :
    IsProportional ι ι'' (u.comp u') (v.comp v') := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨z', hz'⟩ := h'
  refine ⟨z * z', .trans (.of_eq fun i => ?_) (((hz'.comp_left u).zsmul z).trans
    (.trans (.of_eq fun i => ?_) ((hz.comp_right v').trans (.of_eq fun i => ?_))))⟩ <;>
  refine LinearMap.ext fun w => ?_ <;>
  simp only [PartMap.zsmul_toFun, PartMap.comp_toFun, LinearMap.comp_apply,
    LinearMap.smul_apply, map_zsmul, smul_smul]

/-- A proportion read at equal maps. -/
theorem IsProportional.of_eq {ι : PartMap N D E P Q 0} {ι' : PartMap N D' E' P' Q' 0}
    {u w : PartMap N D D' P P' 0} {v t : PartMap N E E' Q Q' 0} (h : IsProportional ι ι' u v)
    (hu : ∀ i, w.toFun i = u.toFun i) (hv : ∀ i, t.toFun i = v.toFun i) :
    IsProportional ι ι' w t := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, .trans (.of_eq fun i => by simp only [PartMap.zsmul_toFun, PartMap.comp_toFun, hu])
    (hz.trans (.of_eq fun i => by simp only [PartMap.comp_toFun, hv]))⟩

/-- Twin maps are homotopic to maps that are monotone at the pairs, have the property `R` and
have proportional parts at the pairs of webs. -/
def HasTwinParts
    (R : ∀ ⦃A A' : DrawnDiagram⦄, Fin A.numCrossings → Fin A.numCrossings →
      Fin A'.numCrossings → Fin A'.numCrossings → GradedChainMap N A A' 0 → Prop)
    {u v : Fin E.numCrossings} {u' v' : Fin E'.numCrossings}
    (ι : PartMap N D E (pairStates D x y 1) (pairStates E u v 1) 0)
    (ι' : PartMap N D' E' (pairStates D' x' y' 1) (pairStates E' u' v' 1) 0)
    (F : GradedChainMap N D D' 0) (G : GradedChainMap N E E' 0) : Prop :=
  ∃ (f : GradedChainMap N D D' 0) (g : GradedChainMap N E E' 0)
    (hf : IsPairMonotone x y x' y' f) (hg : IsPairMonotone u v u' v' g),
    FoamKom.IsHomotopic F f ∧ FoamKom.IsHomotopic G g ∧ R x y x' y' f ∧ R u v u' v' g ∧
      IsProportional ι ι' (hf.cut 1) (hg.cut 1)

/-- **Twin parts compose.** -/
theorem HasTwinParts.comp
    {R : ∀ ⦃A A' : DrawnDiagram⦄, Fin A.numCrossings → Fin A.numCrossings →
      Fin A'.numCrossings → Fin A'.numCrossings → GradedChainMap N A A' 0 → Prop}
    (hR : ∀ ⦃A A' A'' : DrawnDiagram⦄ (a b : Fin A.numCrossings) (a' b' : Fin A'.numCrossings)
      (a'' b'' : Fin A''.numCrossings) (f : GradedChainMap N A A' 0)
      (f' : GradedChainMap N A' A'' 0) (k : GradedChainMap N A A'' 0),
      IsPairMonotone a b a' b' f → IsPairMonotone a' b' a'' b'' f' → R a b a' b' f →
      R a' b' a'' b'' f' → (∀ i, k.toFun i = (f'.toFun i).comp (f.toFun i)) → R a b a'' b'' k)
    {u v : Fin E.numCrossings} {u' v' : Fin E'.numCrossings} {u'' v'' : Fin E''.numCrossings}
    {ι : PartMap N D E (pairStates D x y 1) (pairStates E u v 1) 0}
    {ι' : PartMap N D' E' (pairStates D' x' y' 1) (pairStates E' u' v' 1) 0}
    {ι'' : PartMap N D'' E'' (pairStates D'' x'' y'' 1) (pairStates E'' u'' v'' 1) 0}
    {F : GradedChainMap N D D' 0} {G : GradedChainMap N E E' 0}
    {F' : GradedChainMap N D' D'' 0} {G' : GradedChainMap N E' E'' 0}
    {H : GradedChainMap N D D'' 0} {K : GradedChainMap N E E'' 0}
    (h : HasTwinParts R ι ι' F G) (h' : HasTwinParts R ι' ι'' F' G')
    (hH : FoamKom.IsHomotopic (FoamKom.compose F F') H)
    (hK : FoamKom.IsHomotopic (FoamKom.compose G G') K) : HasTwinParts R ι ι'' H K := by
  obtain ⟨f, g, hf, hg, hFf, hGg, hRf, hRg, hp⟩ := h
  obtain ⟨f', g', hf', hg', hFf', hGg', hRf', hRg', hp'⟩ := h'
  let k : GradedChainMap N D D'' 0 := FoamKom.compose f f'
  let l : GradedChainMap N E E'' 0 := FoamKom.compose g g'
  refine ⟨k, l, hf.comp hf' fun _ => rfl, hg.comp hg' fun _ => rfl,
    hH.symm.trans ((hFf.compose_right F').trans (hFf'.compose_left f)),
    hK.symm.trans ((hGg.compose_right G').trans (hGg'.compose_left g)),
    hR _ _ _ _ _ _ f f' k hf hf' hRf hRf' fun _ => rfl,
    hR _ _ _ _ _ _ g g' l hg hg' hRg hRg' fun _ => rfl,
    (hp.comp hp').of_eq (fun i => hf.cut_comp hf' (fun _ => rfl) 1 i)
      fun i => hg.cut_comp hg' (fun _ => rfl) 1 i⟩

variable {D₀ D₁ : DrawnDiagram}

/-- The part of a sweep through the pair of webs is the composite of the cut parts. -/
theorem sweep_part {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings} (hxy : x ≠ y)
    (hxy' : x' ≠ y') (hsx : D.crossingSign x = -D.crossingSign y)
    {B : GradedChainMap N D₀ D 0} {M : GradedChainMap N D D' 0} {C : GradedChainMap N D' D₁ 0}
    (hB : ∀ r s, B.component r s ≠ 0 → pairDegree D x y s = 0)
    (hC : ∀ s r, C.component s r ≠ 0 → pairDegree D' x' y' s = 0)
    (hM : IsPairMonotone x y x' y' M) (i : ℤ) :
    (C.toFun i).comp ((M.toFun i).comp ((gate D (pairStates D x y b) i).comp (B.toFun i))) =
      (((cutBorn hxy hB fun _ => pairDegree_eq_zero hsx).comp (hM.cut b)).comp
        (cutRead hxy' hC fun _ => pairDegree_eq_zero
          (by rw [hM.sign_moving, hM.sign_waiting, hsx]))).toFun i := by
  refine LinearMap.ext fun w => ?_
  simp only [PartMap.comp_toFun, cutBorn, cutRead, IsPairMonotone.cut_toFun, PartMap.cut_toFun,
    LinearMap.comp_apply, gate_gate, gate_univ, LinearMap.id_apply]
  have h := gate_comp_of_middle M C (P := pairStates D x y b) (P' := pairStates D' x' y' b)
    (P'' := Set.univ) (fun r hr s hs t _ hst => by
      have h1 := pairDegree_eq_zero hsx hr
      have h2 := hC s t hst
      have h3 := hM.keep r s hs
      simp only [pairDegree] at h1 h2
      exact ⟨((crossingDegree_eq_iff hM.sign_moving).1 (by omega)).trans hr.1,
        ((crossingDegree_eq_iff hM.sign_waiting).1 h3).trans hr.2⟩) i (B.toFun i w)
  simp only [gate_univ, LinearMap.id_apply] at h
  exact h.symm

/-- **The parts of whole sweeps.**  A sweep and the opposite sweep, born balanced, monotone at the
moving crossing and read balanced, whose web parts are proportional in each stretch, are the map
through the pair smoothed plus web parts that are proportional up to homotopy. -/
theorem exists_proportional_of_sweep (hD : D.IsUncoloured) (hE : E.IsUncoloured)
    {u v : Fin E.numCrossings} {u' v' : Fin E'.numCrossings} (hxy : x ≠ y) (hxy' : x' ≠ y')
    (huv : u ≠ v) (huv' : u' ≠ v')
    (hsx : D.crossingSign x = -D.crossingSign y) (hsu : E.crossingSign u = -E.crossingSign v)
    {B : GradedChainMap N D₀ D 0} {M : GradedChainMap N D D' 0} {C : GradedChainMap N D' D₁ 0}
    {B₂ : GradedChainMap N D₀ E 0} {M₂ : GradedChainMap N E E' 0}
    {C₂ : GradedChainMap N E' D₁ 0} (hM : IsPairMonotone x y x' y' M)
    (hM₂ : IsPairMonotone u v u' v' M₂)
    (hB : ∀ r s, B.component r s ≠ 0 → pairDegree D x y s = 0)
    (hC : ∀ s r, C.component s r ≠ 0 → pairDegree D' x' y' s = 0)
    (hB₂ : ∀ r s, B₂.component r s ≠ 0 → pairDegree E u v s = 0)
    (hC₂ : ∀ s r, C₂.component s r ≠ 0 → pairDegree E' u' v' s = 0)
    {ι : PartMap N D E (pairStates D x y 1) (pairStates E u v 1) 0}
    {ι' : PartMap N D' E' (pairStates D' x' y' 1) (pairStates E' u' v' 1) 0}
    (hpB : IsProportional (wholePart N D₀) ι (cutBorn hxy hB fun _ => pairDegree_eq_zero hsx)
      (cutBorn huv hB₂ fun _ => pairDegree_eq_zero hsu))
    (hpM : IsProportional ι ι' (hM.cut 1) (hM₂.cut 1))
    (hpC : IsProportional ι' (wholePart N D₁)
      (cutRead hxy' hC fun _ => pairDegree_eq_zero
        (by rw [hM.sign_moving, hM.sign_waiting, hsx]))
      (cutRead huv' hC₂ fun _ => pairDegree_eq_zero
        (by rw [hM₂.sign_moving, hM₂.sign_waiting, hsu])))
    {S : GradedChainMap N D₀ D₁ 0}
    (hS : ∀ i, (C.toFun i).comp ((M.toFun i).comp
      ((gate D (pairStates D x y 0) i).comp (B.toFun i))) = S.toFun i)
    (hS₂ : ∀ i, (C₂.toFun i).comp ((M₂.toFun i).comp
      ((gate E (pairStates E u v 0) i).comp (B₂.toFun i))) = S.toFun i) :
    ∃ (p q zp : GradedChainMap N D₀ D₁ 0) (z : ℤ),
      (∀ i, (C.toFun i).comp ((M.toFun i).comp (B.toFun i)) = S.toFun i + p.toFun i) ∧
      (∀ i, (C₂.toFun i).comp ((M₂.toFun i).comp (B₂.toFun i)) = S.toFun i + q.toFun i) ∧
      (∀ i, zp.toFun i = z • p.toFun i) ∧ FoamKom.IsHomotopic zp q := by
  let U := ((cutBorn hxy hB fun _ => pairDegree_eq_zero hsx).comp (hM.cut 1)).comp
    (cutRead hxy' hC fun _ => pairDegree_eq_zero (b := 1)
      (by rw [hM.sign_moving, hM.sign_waiting, hsx]))
  let V := ((cutBorn huv hB₂ fun _ => pairDegree_eq_zero hsu).comp (hM₂.cut 1)).comp
    (cutRead huv' hC₂ fun _ => pairDegree_eq_zero (b := 1)
      (by rw [hM₂.sign_moving, hM₂.sign_waiting, hsu]))
  obtain ⟨z, hz⟩ := (hpB.comp hpM).comp hpC
  have hzUV : PartMap.IsHomotopic (PartMap.zsmul z U) V :=
    .trans (.of_eq fun i => LinearMap.ext fun w => by
        simp only [PartMap.zsmul_toFun, PartMap.comp_toFun, wholePart_toFun, LinearMap.comp_apply,
          LinearMap.smul_apply, LinearMap.id_apply, U])
      (hz.trans (.of_eq fun i => LinearMap.ext fun w => by
        simp only [PartMap.comp_toFun, wholePart_toFun, LinearMap.comp_apply, LinearMap.id_apply,
          V]))
  refine ⟨U.toChainMap, V.toChainMap, (PartMap.zsmul z U).toChainMap, z,
    fun i => ?_, fun i => ?_, fun i => rfl, PartMap.isHomotopic_iff.1 hzUV⟩
  · obtain ⟨S', P', he, hS', hP'⟩ := exists_pairSplit hD hxy hsx hB hC hM.monotone hM.keep
    rw [he, hS', hS, hP']
    exact congrArg _ (sweep_part hxy hxy' hsx hB hC hM i)
  · obtain ⟨S', P', he, hS', hP'⟩ := exists_pairSplit hE huv hsu hB₂ hC₂ hM₂.monotone hM₂.keep
    rw [he, hS', hS₂, hP']
    exact congrArg _ (sweep_part huv huv' hsu hB₂ hC₂ hM₂ i)

end FurtherProofs.LasagnaBraid

end
