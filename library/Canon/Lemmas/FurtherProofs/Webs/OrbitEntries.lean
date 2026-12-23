/-
Boundaries of the numbers of instantons over orbifolds and the instanton complexes of webs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitDifferential
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ClassNumbers
import Canon.Lemmas.FurtherProofs.Webs.EndGroups
import Canon.Lemmas.FurtherProofs.Webs.Entries

/-!
# The numbers of instantons on one bundle and the complexes

Over a cobordism with two ends the numbers of instantons on one marked bundle are the entries of a
linear map between the instanton complexes of the ends.  The boundary of the numbers over the
orbifold is that of the map.

## Main results

* `InstantonWeb.CylinderCobordism.eq_of_hasEntries_orbitBoundary`: the boundary of a map.
* `InstantonWeb.CylinderCobordism.exists_homotopy_of_hasEntries`: homotopic maps.
-/

open scoped Manifold ContDiff Quaternion
open Set Function FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

section Linear

variable {X Y O O' C D : Type*} {p : O → C} {q : O' → D} {L : (C →₀ ZMod 2) →ₗ[ZMod 2] D →₀ ZMod 2}
  {n : O → O' → ZMod 2}

/-- Entries between parts of the generators which are given with repetitions. -/
private theorem HasEntries.of_comp {f : X → O} {g : Y → O'}
    (h : HasEntries (p ∘ f) (q ∘ g) L fun x y => n (f x) (g y)) (hf : f.Surjective)
    (hg : g.Surjective) : HasEntries p q L n where
  apply_apply x y := by
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hg y
    exact h.apply_apply x y
  apply_eq_zero hx := h.apply_eq_zero (hf.range_comp p ▸ hx)
  apply_apply_eq_zero a _ hy := h.apply_apply_eq_zero a (hg.range_comp q ▸ hy)

open Classical in
private theorem mapDomain_apply_eq_finsum [Finite X] (f : X → O) (m : X → ZMod 2) (t : O) :
    (Finsupp.equivFunOnFinite.symm m).mapDomain f t = ∑ᶠ y, if f y = t then m y else 0 := by
  have := Fintype.ofFinite X
  rw [finsum_eq_sum_of_fintype, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun y _ => Finsupp.single_apply

/-- On the part `p` of the generators the differential `d` is given by the numbers `m`. -/
private structure IsPart [Finite O] (d : (C →₀ ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2) (p : O → C)
    (m : O → O → ZMod 2) : Prop where
  injective : Injective p
  differential_eq (s : O) : d (.single (p s) 1) =
    (Finsupp.equivFunOnFinite.symm (m s)).mapDomain p
  differential_apply {c : C} : c ∉ range p → ∀ s, d (.single c 1) (p s) = 0

/-- The composite with the differential at the start. -/
private theorem HasEntries.comp_differential [Finite O] (h : HasEntries p q L n)
    {d : (C →₀ ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2} {m : O → O → ZMod 2} (hd : IsPart d p m) :
    HasEntries p q (L ∘ₗ d) fun x y => ∑ᶠ z, m x z * n z y where
  apply_apply x y := by
    have := Fintype.ofFinite O
    rw [finsum_eq_sum_of_fintype, LinearMap.comp_apply, hd.differential_eq, Finsupp.mapDomain,
      map_finsuppSum, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_one (Finsupp.equivFunOnFinite.symm _ _), ← smul_eq_mul, ← Finsupp.smul_single,
      map_smul, Finsupp.smul_apply, h.apply_apply]
    rfl
  apply_eq_zero {c} hc := by
    rw [LinearMap.comp_apply, ← (d (.single c 1)).sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun z hz => ?_
    have h1 : z ∉ range p := by
      rintro ⟨s, rfl⟩
      exact Finsupp.mem_support_iff.1 hz (hd.differential_apply hc s)
    show L (.single z (d (.single c 1) z)) = 0
    rw [← mul_one (d _ z), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, h.apply_eq_zero h1,
      smul_zero]
  apply_apply_eq_zero a _ hy := h.apply_apply_eq_zero (d a) hy

/-- The composite with the differential at the end. -/
private theorem HasEntries.differential_comp [Finite O'] (h : HasEntries p q L n)
    {d : (D →₀ ZMod 2) →ₗ[ZMod 2] D →₀ ZMod 2} {m : O' → O' → ZMod 2} (hd : IsPart d q m) :
    HasEntries p q (d ∘ₗ L) fun x y => ∑ᶠ z, n x z * m z y := by
  have := Fintype.ofFinite O'
  have h1 (a : C →₀ ZMod 2) : d (L a) = ∑ z, L a (q z) • (Finsupp.equivFunOnFinite.symm
      (m z)).mapDomain q := by
    have h2 : L a = ∑ z, Finsupp.single (q z) (L a (q z)) := by
      ext y
      rw [Finsupp.finsetSum_apply]
      by_cases hy : y ∈ range q
      · obtain ⟨y, rfl⟩ := hy
        rw [Finset.sum_eq_single y (fun z _ hz => Finsupp.single_eq_of_ne' (hd.injective.ne hz))
          fun hy => (hy (Finset.mem_univ y)).elim, Finsupp.single_eq_same]
      · rw [h.apply_apply_eq_zero a hy]
        exact (Finset.sum_eq_zero fun z _ => Finsupp.single_eq_of_ne' fun h => hy ⟨z, h⟩).symm
    conv_lhs => rw [h2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hd.differential_eq, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨fun x y => ?_, fun hc => ?_, fun a y hy => ?_⟩
  · rw [finsum_eq_sum_of_fintype, LinearMap.comp_apply, h1, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finsupp.smul_apply, Finsupp.mapDomain_apply hd.injective, h.apply_apply]
    rfl
  · rw [LinearMap.comp_apply, h.apply_eq_zero hc, map_zero]
  · rw [LinearMap.comp_apply, h1, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun z _ => by
      rw [Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range _ _ hy, smul_zero]

end Linear

/-- Values at two ends. -/
private def pair {A : Fin 1 ⊕ Fin 1 → Type*} (s : A (.inl 0)) (t : A (.inr 0)) : ∀ e, A e
  | .inl 0 => s
  | .inr 0 => t

/-- The boundary of a function of the orbits at two ends. -/
private theorem orbitBoundary_pair {N : Fin 1 ⊕ Fin 1 → ModTwoSlice}
    {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (f : (∀ k, (N k).datum.Orbit (G k)) → ZMod 2) (s : (N (.inl 0)).datum.Orbit (G (.inl 0)))
    (t : (N (.inr 0)).datum.Orbit (G (.inr 0))) :
    ModTwoSlice.orbitBoundary G (Sum.elim (fun _ => -1) fun _ => 1) f (pair s t) =
      (∑ᶠ z, (N (.inl 0)).orbitDifferential _ s z * f (pair z t)) +
        ∑ᶠ z, f (pair s z) * (N (.inr 0)).orbitDifferential _ z t := by
  rw [ModTwoSlice.orbitBoundary, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
  refine congrArg₂ (· + ·) (finsum_congr fun z => ?_) (finsum_congr fun z => ?_)
  · rw [if_neg (by norm_num)]
    refine congrArg (_ * f ·) (funext fun e => ?_)
    fin_cases e <;> simp [pair]
  · rw [if_pos (by norm_num), mul_comm]
    refine congrArg (f · * _) (funext fun e => ?_)
    fin_cases e <;> simp [pair]

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M] {S U w : Set M}

local instance : BorelSpace M := ⟨rfl⟩

section End

variable {a : FloerData (𝓡 3) S U w} {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
  {c : MarkedConnection a.atlas U w}
  {T : SliceTerm (markedSlice a.metric a.isOriented hA c).quaternions}

/-- The orbits are the generators of the official complex on the bundle. -/
theorem toClass_eq_iff (hf : Official.IsFree a)
    (hT : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection T)
    (s t : T.CriticalClass) : toClass hT s = toClass hT t ↔
      SliceDatum.orbit (N := (markedSlice a.metric a.isOriented hA c).datum T)
        (turnGroup (A := a.atlas) {τ | c.bundle.IsBundleIso c.bundle τ ∧
          c.spin.IsCompatible c.spin (U \ (S ∪ w)) τ}) s = SliceDatum.orbit _ t := by
  induction s, t using Quotient.inductionOn₂ with | _ X Y
  rw [toClass_mk, toClass_mk]
  refine (GaugeAnalysis.criticalClass_eq_iff a _ _).trans (Iff.trans (exists_congr fun τ => ?_)
    ((hf.isSymmetryGroup (c := c)).orbit_eq_iff (N := markedSlice a.metric a.isOriented hA c)
      (S := T)).symm)
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩

/-- **The official complex on one bundle** counts orbits over the orbifold. -/
private theorem isPart_orbitDifferential (hf : Official.IsFree a)
    (hT : IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection T)
    (hN : ((markedSlice a.metric a.isOriented hA c).datum T).IsRegularModTwo)
    {G : Subgroup (Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
    (hG : G = turnGroup {τ | c.bundle.IsBundleIso c.bundle τ ∧
      c.spin.IsCompatible c.spin (U \ (S ∪ w)) τ}) :
    ∃ _ : Finite (hN.slice.datum.Orbit G), ∃ p : hN.slice.datum.Orbit G → a.CriticalClass,
      (∀ x : T.CriticalClass, p (SliceDatum.orbit (N := hN.slice.datum) G x) = toClass hT x) ∧
        IsPart a.differential p (hN.slice.orbitDifferential G) := by
  have h0 (s t : hN.slice.Generator) : toClass hT s = toClass hT t ↔
      SliceDatum.orbit G s = SliceDatum.orbit G t := hG ▸ toClass_eq_iff hf hT s t
  obtain ⟨Γ, h2⟩ := exists_isQuotient hT hf hN
  have h3 (s : hN.slice.datum.Orbit G) : SliceDatum.orbit G s.out = s := s.out_eq
  have h4 (x : hN.slice.Generator) := (h0 _ x).2 (h3 (SliceDatum.orbit G x))
  have h5 : Finite (hN.slice.datum.Orbit G) :=
    .of_surjective (fun x : hN.slice.Generator => SliceDatum.orbit G x) fun s => ⟨s.out, h3 s⟩
  refine ⟨h5, fun s => toClass hT s.out, h4, fun s t h => ?_, fun s => ?_, fun {x} hx s => ?_⟩
  · rw [← h3 s, ← h3 t]
    exact (h0 _ _).1 h
  · have h6 : toClass hT = (fun s : hN.slice.datum.Orbit G => toClass hT s.out) ∘
        fun x : hN.slice.Generator => SliceDatum.orbit G x := funext fun x => (h4 x).symm
    refine (h2.differential_eq _).trans ((congrArg (Finsupp.mapDomain · _) h6).trans
      (Finsupp.mapDomain_comp.trans (congrArg _ (Finsupp.ext fun t => ?_))))
    exact mapDomain_apply_eq_finsum (X := hN.slice.Generator) _ _ t
  · refine h2.differential_apply (fun ⟨y, hy⟩ => hx ⟨SliceDatum.orbit G y, ?_⟩) _
    exact (h4 y).trans hy

end End

namespace CylinderCobordism

variable {S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions}

private theorem endOrbits_eq (x : T.CriticalClass) (y : T'.CriticalClass) : X.endOrbits ha hb x y =
    pair (SliceDatum.orbit _ x) (SliceDatum.orbit _ y) := by
  funext e
  fin_cases e <;> rfl

/-- **The boundary over the orbifolds** at the two ends is that of the official complexes. -/
theorem eq_of_hasEntries_orbitBoundary (haf : Official.IsFree a) (hbf : Official.IsFree b)
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
    {f : (∀ e, (hN e).slice.datum.Orbit (X.endGroup ha hb α β e)) → ZMod 2}
    {L L' : (a.CriticalClass →₀ ZMod 2) →ₗ[ZMod 2] b.CriticalClass →₀ ZMod 2}
    (h : HasEntries (toClass hT) (toClass hT') L fun x y => f (X.endOrbits ha hb x y))
    (h' : HasEntries (toClass hT) (toClass hT') L' fun x y =>
      ModTwoSlice.orbitBoundary (N := fun e => (hN e).slice) (X.endGroup ha hb α β)
        (Sum.elim (fun _ => -1) fun _ => 1) f (X.endOrbits ha hb x y)) :
    L' = L ∘ₗ a.differential + b.differential ∘ₗ L := by
  obtain ⟨_, p, hp, hd⟩ := isPart_orbitDifferential (c := α) haf hT (hN (.inl 0))
    (G := X.endGroup ha hb α β (.inl 0)) rfl
  obtain ⟨_, q, hq, hd'⟩ := isPart_orbitDifferential (c := β) hbf hT' (hN (.inr 0))
    (G := X.endGroup ha hb α β (.inr 0)) rfl
  have h1 {L : (a.CriticalClass →₀ ZMod 2) →ₗ[ZMod 2] b.CriticalClass →₀ ZMod 2}
      {f : (∀ e, (hN e).slice.datum.Orbit (X.endGroup ha hb α β e)) → ZMod 2}
      (h : HasEntries (toClass hT) (toClass hT') L fun x y => f (X.endOrbits ha hb x y)) :
      HasEntries p q L fun s t => f (pair s t) := by
    refine HasEntries.of_comp (f := fun x => SliceDatum.orbit _ x)
      (g := fun y => SliceDatum.orbit _ y) ?_ Quot.mk_surjective Quot.mk_surjective
    have e1 : toClass hT = p ∘ fun x => SliceDatum.orbit _ x := funext fun x => (hp x).symm
    have e2 : toClass hT' = q ∘ fun x => SliceDatum.orbit _ x := funext fun x => (hq x).symm
    rw [e1, e2] at h
    simp only [X.endOrbits_eq] at h
    exact h
  refine (h1 h').eq (Eq.mp (congrArg (HasEntries p q _) ?_)
    (((h1 h).comp_differential hd).add ((h1 h).differential_comp hd')))
  exact funext₂ fun s t => (orbitBoundary_pair (N := fun e => (hN e).slice) f s t).symm

/-- **Homotopic numbers** of instantons over the orbifolds give homotopic maps of chains. -/
theorem exists_homotopy_of_hasEntries (haf : Official.IsFree a) (hbf : Official.IsFree b)
    (hT : IsTermOf a.metric a.isOriented ha a.perturbation α.spin α.isConnection T)
    (hT' : IsTermOf b.metric b.isOriented hb b.perturbation β.spin β.isConnection T')
    (hN : ∀ e, ((X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e)).IsRegularModTwo)
    {n n' : (∀ e, (hN e).slice.datum.Orbit (X.endGroup ha hb α β e)) → ZMod 2}
    {L L' : (a.CriticalClass →₀ ZMod 2) →ₗ[ZMod 2] b.CriticalClass →₀ ZMod 2}
    (h : HasEntries (toClass hT) (toClass hT') L fun x y => n (X.endOrbits ha hb x y))
    (h' : HasEntries (toClass hT) (toClass hT') L' fun x y => n' (X.endOrbits ha hb x y))
    (hn : ∃ f, ∀ s, n s + n' s = ModTwoSlice.orbitBoundary (N := fun e => (hN e).slice)
      (X.endGroup ha hb α β) (Sum.elim (fun _ => -1) fun _ => 1) f s) :
    ∃ H, L + L' = H ∘ₗ a.differential + b.differential ∘ₗ H := by
  obtain ⟨f, hf⟩ := hn
  have : Finite T'.CriticalClass := inferInstanceAs (Finite (hN (.inr 0)).slice.Generator)
  obtain ⟨H, hH⟩ := exists_hasEntries (toClass hT) (toClass hT')
    (n := fun x y => f (X.endOrbits ha hb x y)) fun x x' y y' hx hy => by
      rw [X.endOrbits_eq, X.endOrbits_eq]
      exact congrArg f (congrArg₂ pair ((toClass_eq_iff haf hT x x').1 hx)
        ((toClass_eq_iff hbf hT' y y').1 hy))
  have h1 := h.add h'
  exact ⟨H, X.eq_of_hasEntries_orbitBoundary haf hbf hT hT' hN hH
    ⟨fun x y => (h1.apply_apply x y).trans (hf _), h1.apply_eq_zero, h1.apply_apply_eq_zero⟩⟩

end CylinderCobordism

end InstantonWeb
