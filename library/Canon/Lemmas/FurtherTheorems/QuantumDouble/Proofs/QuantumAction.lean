import Canon.FurtherTheorems.QuantumModularAction
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.PathReturn

/-!
# Actions on the quantum spaces of a feed

A composite of mutations and relabellings of a feed with multipliers `1` gives automorphisms of the
quantum `X`-space and of the quantum double.  They depend only on the values at the positive points.

## Main results

* `FurtherTheorems.QuantumDouble.exists_isQuantumMutation`: the quantum mutations.
* `FurtherTheorems.QuantumDouble.exists_quantumAction`: an action by such composites on the positive
  points gives an action on the quantum spaces.
* `FurtherTheorems.QuantumDouble.isQuantumTransformation_one`: a run that returns on the basic tropical
  points gives the identity.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open CategoryTheory Opposite
open Cluster Cluster.Feed Cluster.Feed.QuantumTorus Cluster.IsQuantumDouble QuantumModularAction
open Cluster.QuantumXVarietySanity (unitFeed unitFeed_ε pathFunctor)

/-- The map of the quantum tori of a composite of mutations and feed isomorphisms. -/
def toriMap {x y : Paths IndexedFeed.{0}} (w : x ⟶ y) :
    quantumTori (unitFeed x) ⟶ quantumTori (unitFeed y) :=
  (pathFunctor.map w, doublePathFunctor.map w)

/-- The map of the quantum tori of a composite of two. -/
theorem toriMap_comp {x y y' : Paths IndexedFeed.{0}} (w : x ⟶ y) (v : y ⟶ y') :
    toriMap (w ≫ v) = toriMap w ≫ toriMap v :=
  Prod.ext (pathFunctor.map_comp w v) (doublePathFunctor.map_comp w v)

/-- The map of the quantum tori of the empty composite. -/
theorem toriMap_id (x : Paths IndexedFeed.{0}) : toriMap (𝟙 x) = 𝟙 _ :=
  Prod.ext (pathFunctor.map_id x) (doublePathFunctor.map_id x)

/-- The map of the quantum tori of a mutation is the quantum mutation. -/
theorem isQuantumMutation_toriMap {x y : IndexedFeed.{0}} (hx : HasUnitMultipliers x) (k : x.1)
    (μ : x.1 ≃ y.1) (h : x.2.IsMutation y.2 k μ) :
    IsQuantumMutation (unitFeed x) (unitFeed y) k μ (toriMap (mutationPath k μ h)) := by
  have hy : HasUnitMultipliers y := hasUnitMultipliers_of_letter (Sum.inr ⟨(k, μ), h⟩) hx
  have hX : ∀ z, pullbackX (toriMap (mutationPath k μ h)) z =
      TorusHom.toRingHom (QuantumXVarietySanity.mutationTorusHom k μ h) z := fun z =>
    congrArg (fun m => TorusHom.toRingHom m.unop z)
      (QuantumXVarietySanity.pathFunctor_mutationPath k μ h)
  have hD : ∀ z, pullbackD (toriMap (mutationPath k μ h)) z =
      TorusHom.toRingHom (doubleMutationHom k μ h) z := fun z =>
    congrArg (fun m => TorusHom.toRingHom m.unop z) (doublePathFunctor_mutationPath k μ h)
  refine ⟨?_, (hX _).trans (QuantumXVarietySanity.mutationTorusHom_qRoot hx k μ h),
    (hD _).trans (doubleMutationHom_qRoot k μ h), fun j =>
    ⟨(hX _).trans (QuantumXVarietySanity.mutationTorusHom_X hx k μ h j),
      (hD _).trans (doubleMutationHom_X k μ h j), (hD _).trans (doubleMutationHom_B k μ h j)⟩⟩
  rwa [QuantumXVarietySanity.toRationalFeed_unitFeed hx,
    QuantumXVarietySanity.toRationalFeed_unitFeed hy]

/-- The map of the quantum tori of a feed isomorphism is the relabelling. -/
theorem isQuantumRelabelling_toriMap {x y : IndexedFeed.{0}} (hx : HasUnitMultipliers x)
    (σ : x.1 ≃ y.1) (h : x.2.IsIsomorphism y.2 σ) :
    IsQuantumRelabelling (unitFeed x) (unitFeed y) σ (toriMap (isoPath σ h)) := by
  have hy : HasUnitMultipliers y := hasUnitMultipliers_of_letter (Sum.inl ⟨σ, h⟩) hx
  have hX : ∀ z, pullbackX (toriMap (isoPath σ h)) z =
      TorusHom.toRingHom (QuantumXVarietySanity.relabelHom σ h) z := fun z =>
    congrArg (fun m => TorusHom.toRingHom m.unop z) (QuantumXVarietySanity.pathFunctor_isoPath σ h)
  have hD : ∀ z, pullbackD (toriMap (isoPath σ h)) z =
      TorusHom.toRingHom (doubleRelabelHom σ h) z := fun z =>
    congrArg (fun m => TorusHom.toRingHom m.unop z) (doublePathFunctor_isoPath σ h)
  refine ⟨?_, (hX _).trans (QuantumXVarietySanity.relabelHom_qRoot σ h),
    (hD _).trans (doubleRelabelHom_qRoot σ h), fun j =>
    ⟨(hX _).trans (QuantumXVarietySanity.relabelHom_X σ h j),
      (hD _).trans (doubleRelabelHom_X σ h j), (hD _).trans (doubleRelabelHom_B σ h j)⟩⟩
  rwa [QuantumXVarietySanity.toRationalFeed_unitFeed hx,
    QuantumXVarietySanity.toRationalFeed_unitFeed hy]

/-- Between feeds with multipliers `1` a mutation of the matrix is a mutation of the feeds. -/
theorem isMutation_of_matrix {I J : Type} [Finite I] [Finite J] [DecidableEq I]
    {f : RationalFeed I} {g : RationalFeed J} (hf : ∀ i, f.d i = 1) (hg : ∀ j, g.d j = 1) {k : I}
    {μ : I ≃ J} (h : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    f.IsMutation g k μ := by
  refine ⟨fun a => (hg _).trans (hf a).symm,
    fun a b hab => (h a b).trans (matrixMutation_of_eq id _ k a b hab), fun a b ha hb h' => ?_,
    fun a b ha hb h' => ?_⟩
  · refine (h a b).trans ((matrixMutation_of_ne id _ k a b ha hb).trans ?_)
    simp only [id]
    rcases mul_nonpos_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_left h1, max_eq_left (neg_nonneg.2 h2)]
      ring
    · rw [max_eq_right h1, max_eq_right (neg_nonpos.2 h2)]
      ring
  · refine (h a b).trans ((matrixMutation_of_ne id _ k a b ha hb).trans ?_)
    simp only [id]
    rcases mul_pos_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_left h1.le, max_eq_right (neg_nonpos.2 h2.le), abs_of_pos h1]
      ring
    · rw [max_eq_right h1.le, max_eq_left (neg_nonneg.2 h2.le), abs_of_neg h1]
      ring

/-- A feed with multipliers `1` has a mutation in every direction. -/
theorem exists_isMutation {I : Type} [Finite I] [DecidableEq I] {f : RationalFeed I}
    (hf : ∀ i, f.d i = 1) (k : I) :
    ∃ h : RationalFeed I, (∀ i, h.d i = 1) ∧ h.ε = matrixMutation id f.ε k ∧
      f.IsMutation h k (Equiv.refl I) := by
  have hε : ∀ i j, f.ε i j = -f.ε j i := fun i j => by
    have h1 := f.skew i j
    rw [hf, hf, div_one, div_one] at h1
    exact_mod_cast h1
  exact ⟨⟨matrixMutation id f.ε k, fun _ => 1, fun _ => one_pos, fun i j => by
    simp [matrixMutation_apply_eq_neg _ hε k i j]⟩, fun _ => rfl, rfl,
    isMutation_of_matrix hf (fun _ => rfl) fun _ _ => rfl⟩

/-- A feed with multipliers `1` has a run along every list. -/
theorem exists_isRunPath_list {x : IndexedFeed.{0}} (hx : HasUnitMultipliers x) (ks : List x.1) :
    ∃ (h : RationalFeed x.1)
      (r : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj ⟨x.1, h⟩),
      (∀ i, h.d i = 1) ∧ IsRunPath x ks h r := by
  classical
  induction ks using List.reverseRecOn with
  | nil => exact ⟨x.2, 𝟙 _, hx, .nil⟩
  | append_singleton ks k ih =>
    obtain ⟨h, r, hh, hr⟩ := ih
    obtain ⟨h', hh', -, hμ⟩ := exists_isMutation hh k
    exact ⟨h', _, hh', hr.concat k hμ⟩

/-- A run followed by a composite of quantum mutations is such a composite. -/
theorem IsRunPath.isQuantumComposite {x : IndexedFeed.{0}} (hx : HasUnitMultipliers x)
    {ks : List x.1} {h : RationalFeed x.1}
    {r : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj ⟨x.1, h⟩}
    (hr : IsRunPath x ks h r) {g : Feed x.1} {σ : Equiv.Perm x.1} {ls : List x.1}
    {β : quantumTori (unitFeed ⟨x.1, h⟩) ⟶ quantumTori g}
    (hβ : IsQuantumComposite g σ (unitFeed ⟨x.1, h⟩) ls β) :
    IsQuantumComposite g σ (unitFeed x) (ks ++ ls) (toriMap r ≫ β) := by
  induction hr generalizing ls with
  | nil =>
    exact cast (congrArg (IsQuantumComposite g σ (unitFeed x) ls)
      ((Category.id_comp β).symm.trans (congrArg (· ≫ β) (toriMap_id _).symm))) hβ
  | @concat ks h h' r hr k hμ ih =>
    have hh : HasUnitMultipliers ⟨x.1, h⟩ := hasUnitMultipliers_of_path r hx
    have h1 := ih (ls := k :: ls) ⟨_, _, _,
      isQuantumMutation_toriMap (x := ⟨x.1, h⟩) (y := ⟨x.1, h'⟩) hh k (Equiv.refl _) hμ, hβ, rfl⟩
    rw [List.append_assoc]
    exact cast (congrArg (IsQuantumComposite g σ (unitFeed x) (ks ++ k :: ls))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) (toriMap_comp _ _).symm))) h1

/-- Composites of mutations and feed isomorphisms that agree on the positive points give the same
map of the quantum tori. -/
theorem toriMap_eq {x y : Paths IndexedFeed.{0}} (hx : HasUnitMultipliers x) {p q : x ⟶ y}
    (h : ∀ z : x.1 → ℝ, (∀ i, 0 < z i) → pathValue z p = pathValue z q) :
    toriMap p = toriMap q :=
  Prod.ext (pathFunctor_map_eq hx p q h) (doublePathFunctor_map_eq hx p q h)

/-- A composite that is trivial on the double is trivial on both quantum tori. -/
theorem toriMap_eq_id {x : Paths IndexedFeed.{0}} (hx : HasUnitMultipliers x) {w : x ⟶ x}
    (h : doublePathFunctor.map w = 𝟙 _) : toriMap w = 𝟙 _ :=
  Prod.ext ((pathFunctor_eq hx (h.trans (doublePathFunctor.map_id x).symm)).trans
    (pathFunctor.map_id x)) h

/-- The map of the quantum tori of a loop is an automorphism. -/
theorem exists_aut_toriMap {x : Paths IndexedFeed.{0}} (hx : HasUnitMultipliers x) (w : x ⟶ x) :
    ∃ a : Aut (quantumTori (unitFeed x)), a.hom = toriMap w := by
  obtain ⟨w', hw, hz⟩ := exists_reverse w
  have h1 : toriMap (w ≫ w') = toriMap (𝟙 x) :=
    toriMap_eq hx fun z hz' => (pathValue_comp _ _ _).trans (hz z hz')
  exact ⟨⟨toriMap w, toriMap w', (toriMap_comp _ _).symm.trans (h1.trans (toriMap_id x)),
    (toriMap_comp _ _).symm.trans
      (toriMap_eq_id hx ((doublePathFunctor.map_comp _ _).trans hw))⟩, rfl⟩

attribute [local instance] FintypeCat.fintype in
open Classical in
/-- The composite of the quantum mutations along a list and of a relabelling, as a path. -/
theorem exists_transformationPath {x : IndexedFeed.{0}} (hx : HasUnitMultipliers x) (ks : List x.1)
    (π : Equiv.Perm x.1)
    (hε : ∀ i j, ks.foldl (matrixMutation id) x.2.ε (π i) (π j) = x.2.ε i j) :
    ∃ w : (Paths.of IndexedFeed.{0}).obj x ⟶ (Paths.of IndexedFeed.{0}).obj x,
      IsQuantumComposite (unitFeed x) π.symm (unitFeed x) ks (toriMap w) ∧
      (∀ z : x.1 → ℝ, pathValue z w = xMutationRun x.2.ε ks z ∘ π) ∧
      ((∀ l i, tropicalXRun x.2.ε ks (Pi.single l 1) (π i) = if l = i then 1 else 0) →
        toriMap w = 𝟙 _) := by
  obtain ⟨h, r, hh, hr⟩ := exists_isRunPath_list hx ks
  have hπ : h.IsIsomorphism x.2 π.symm := ⟨fun i j => by
    rw [hr.ε_eq, ← hε, π.apply_symm_apply, π.apply_symm_apply], fun i => (hx _).trans (hh i).symm⟩
  have h1 := hr.isQuantumComposite hx (ls := [])
    (isQuantumRelabelling_toriMap (x := ⟨x.1, h⟩) (y := x) hh π.symm hπ)
  rw [List.append_nil] at h1
  refine ⟨r ≫ isoPath (f := ⟨x.1, h⟩) (g := x) π.symm hπ,
    cast (congrArg (IsQuantumComposite (unitFeed x) π.symm (unitFeed x) ks)
      (toriMap_comp _ _).symm) h1, fun z => ?_, fun hp =>
    toriMap_eq_id hx (hr.doublePathFunctor_eq_id hx hπ hp)⟩
  exact (pathValue_comp _ _ _).trans (congrArg (· ∘ π) (hr.pathValue_eq z))

attribute [local instance] FintypeCat.fintype in
open Classical in
/-- **A run that returns on the basic tropical points gives the identity of the quantum spaces.** -/
theorem isQuantumTransformation_one {x : IndexedFeed.{0}} (hx : HasUnitMultipliers x)
    {ks : List x.1} {π : Equiv.Perm x.1}
    (h : ∀ l i, tropicalXRun x.2.ε ks (Pi.single l 1) (π i) = if l = i then 1 else 0) :
    IsClusterTransformationMap (unitFeed x) ks π 1 := by
  obtain ⟨w, hw, -, hp⟩ := exists_transformationPath hx ks π
    (foldl_matrixMutation_eq_of_return (ε_eq_neg hx) h)
  exact cast (congrArg (IsQuantumComposite (unitFeed x) π.symm (unitFeed x) ks) (hp h)) hw

open Classical in
/-- **An action by composites of mutations on the positive points gives an action on the quantum
spaces.** -/
theorem exists_quantumAction {x : IndexedFeed.{0}} (hx : HasUnitMultipliers x) {G : Type*}
    [Group G] (ks : G → List x.1) (π : G → Equiv.Perm x.1)
    (hε : ∀ g i j, (ks g).foldl (matrixMutation id) x.2.ε (π g i) (π g j) = x.2.ε i j)
    (hmul : ∀ g h (z : x.1 → ℝ), (∀ i, 0 < z i) →
      xMutationRun x.2.ε (ks (g * h)) z ∘ π (g * h) =
        xMutationRun x.2.ε (ks g) (xMutationRun x.2.ε (ks h) z ∘ π h) ∘ π g) :
    ∃ ρ : G →* QuantumAut (unitFeed x), ∀ g ls (σ : Equiv.Perm x.1),
      (∀ i j, ls.foldl (matrixMutation id) x.2.ε (σ i) (σ j) = x.2.ε i j) →
      (∀ z : x.1 → ℝ, (∀ i, 0 < z i) →
        xMutationRun x.2.ε ls z ∘ σ = xMutationRun x.2.ε (ks g) z ∘ π g) →
      IsClusterTransformationMap (unitFeed x) ls σ (ρ g) := by
  choose w hw hz _ using fun g => exists_transformationPath hx (ks g) (π g) (hε g)
  choose a ha using fun g => exists_aut_toriMap (x := (Paths.of _).obj x) hx (w g)
  have hx' : HasUnitMultipliers ((Paths.of IndexedFeed.{0}).obj x) := hx
  refine ⟨MonoidHom.mk' a fun g h => ?_, fun g ls σ hσ hls => ?_⟩
  · refine Iso.ext ((ha (g * h)).trans ((toriMap_eq hx' fun z hz' => ?_).trans
      ((toriMap_comp (w h) (w g)).trans (congrArg₂ (· ≫ ·) (ha h).symm (ha g).symm))))
    exact (hz _ z).trans ((hmul g h z hz').trans (((pathValue_comp z (w h) (w g)).trans
      ((hz g _).trans (congrArg (fun y => xMutationRun x.2.ε (ks g) y ∘ π g) (hz h z)))).symm))
  · obtain ⟨v, hv, hvz, -⟩ := exists_transformationPath hx ls σ hσ
    have h1 : toriMap v = (a g).hom := (toriMap_eq hx' fun z hz' =>
      (hvz z).trans ((hls z hz').trans (hz g z).symm)).trans (ha g).symm
    exact cast (congrArg (IsQuantumComposite (unitFeed x) σ.symm (unitFeed x) ls) h1) hv

section Feed

variable {I : Type} [Finite I] {f : Feed I}

/-- A feed with multipliers `1` has rational multipliers `1`. -/
theorem hasUnitMultipliers_toRationalFeed (hf : ∀ i, f.d i = 1) :
    HasUnitMultipliers ⟨.of I, f.toRationalFeed⟩ := fun i => by
  show ((f.d i : ℕ) : ℚ) = 1
  rw [hf, Nat.cast_one]

/-- A feed with multipliers `1` is the feed of its rational form. -/
theorem unitFeed_toRationalFeed (hf : ∀ i, f.d i = 1) :
    unitFeed ⟨.of I, f.toRationalFeed⟩ = f := by
  have h1 : (unitFeed ⟨.of I, f.toRationalFeed⟩).ε = f.ε :=
    unitFeed_ε (hasUnitMultipliers_toRationalFeed hf)
  have h2 : (unitFeed ⟨.of I, f.toRationalFeed⟩).d = f.d := funext fun i => (hf i).symm
  revert h1 h2
  generalize unitFeed ⟨.of I, f.toRationalFeed⟩ = g
  intro h1 h2
  cases f
  cases g
  cases h1
  cases h2
  rfl

variable [DecidableEq I]

/-- **A mutation of the matrix gives a quantum mutation** between feeds with multipliers `1`. -/
theorem exists_isQuantumMutation (hf : ∀ i, f.d i = 1) {J : Type} [Finite J] {g : Feed J}
    (hg : ∀ j, g.d j = 1) {k : I} {μ : I ≃ J}
    (h : ∀ a b, g.ε (μ a) (μ b) = matrixMutation id f.ε k a b) :
    ∃ φ, IsQuantumMutation f g k μ φ := by
  have h1 := isQuantumMutation_toriMap (x := ⟨.of I, f.toRationalFeed⟩)
    (y := ⟨.of J, g.toRationalFeed⟩) (hasUnitMultipliers_toRationalFeed hf) k μ
    (isMutation_of_matrix (hasUnitMultipliers_toRationalFeed hf)
      (hasUnitMultipliers_toRationalFeed hg) h)
  have h2 := Exists.intro (p := fun φ => IsQuantumMutation _ _ k μ φ) _ h1
  rwa [unitFeed_toRationalFeed hf, unitFeed_toRationalFeed hg] at h2

/-- **A run that returns on the basic tropical points gives the identity of the quantum spaces.** -/
theorem isQuantumTransformation_one_of_return (hf : ∀ i, f.d i = 1) {ks : List I}
    {π : Equiv.Perm I}
    (h : ∀ l i, tropicalXRun f.ε ks (Pi.single l 1) (π i) = if l = i then 1 else 0) :
    IsClusterTransformationMap f ks π 1 := by
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h1 := isQuantumTransformation_one (hasUnitMultipliers_toRationalFeed hf) h
  rwa [unitFeed_toRationalFeed hf] at h1

/-- **An action by composites of mutations on the positive points gives an action on the quantum
spaces.** -/
theorem exists_quantumAction_feed (hf : ∀ i, f.d i = 1) {G : Type*} [Group G] (ks : G → List I)
    (π : G → Equiv.Perm I)
    (hε : ∀ g i j, (ks g).foldl (matrixMutation id) f.ε (π g i) (π g j) = f.ε i j)
    (hmul : ∀ g h (z : I → ℝ), (∀ i, 0 < z i) →
      xMutationRun f.ε (ks (g * h)) z ∘ π (g * h) =
        xMutationRun f.ε (ks g) (xMutationRun f.ε (ks h) z ∘ π h) ∘ π g) :
    ∃ ρ : G →* QuantumAut f, ∀ g ls (σ : Equiv.Perm I),
      (∀ z : I → ℝ, (∀ i, 0 < z i) →
        xMutationRun f.ε ls z ∘ σ = xMutationRun f.ε (ks g) z ∘ π g) →
      IsClusterTransformationMap f ls σ (ρ g) := by
  obtain rfl : ‹DecidableEq I› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have h1 := exists_quantumAction (hasUnitMultipliers_toRationalFeed hf) ks π hε hmul
  rw [unitFeed_toRationalFeed hf] at h1
  obtain ⟨ρ, hρ⟩ := h1
  classical
  cases nonempty_fintype I
  have hskew : ∀ i j : I, f.ε i j = -f.ε j i := ε_eq_neg (hasUnitMultipliers_toRationalFeed hf)
  exact ⟨ρ, fun g ls σ h => hρ g ls σ (fun i j =>
    (foldl_matrixMutation_eq_of_run_eq hskew h i j).trans (hε g i j)) h⟩

end Feed

end FurtherTheorems.QuantumDouble
