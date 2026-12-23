/-
Values of the map of chains of a cobordism of marked bifolds and of the map on homology.
-/
import Canon.InstantonFloer.Webs.Cobordism

/-!
# Values of the chain map and of the map on homology of a cobordism

The entries of `InstantonWeb.CylinderCobordism.chainMap` in terms of the moduli spaces, the case
of a single counted instanton and the case of none, and the algebra of
`InstantonWeb.CylinderCobordism.InducesMap`: the map on homology depends only on the chain homotopy
class of the map of chains, identities and composition.

## Main results

* `InstantonWeb.CylinderCobordism.chainMap_single_eq_single`: one instanton counts once.
* `InstantonWeb.CylinderCobordism.chainMap_eq_zero`: without instantons of index zero the map of
  chains is zero.
* `InstantonWeb.CylinderCobordism.inducedMap_mk_of_comm`: the map on homology takes the class of a
  cycle to the class of its image.
* `InstantonWeb.CylinderCobordism.InducesMap.eq_comp`: composition.
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonWeb

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' S'' U'' w'' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {c : FloerData I S'' U'' w''} {S₄ U₄ w₄ S₅ U₅ w₅ S₆ U₆ w₆ : Set (ℝ × M)}

namespace CylinderCobordism

variable (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)

/-! ### The map of chains -/

/-- The map of chains on a generator is the sum of the targets, weighted with their counts. -/
theorem chainMap_single (x : a.CriticalClass) :
    X.chainMap (Finsupp.single x 1) =
      ∑ᶠ y, Finsupp.single y ((Nat.card (X.ModuliSpace x y) : ℕ) : ZMod 2) := by
  simp [chainMap, Finsupp.linearCombination_single]

/-- Where only finitely many counts out of `x` are odd, the entry from `x` to `y` is the count
modulo two. -/
theorem chainMap_single_apply_of_finite {x : a.CriticalClass}
    (h : {y | ((Nat.card (X.ModuliSpace x y) : ℕ) : ZMod 2) ≠ 0}.Finite) (y : b.CriticalClass) :
    X.chainMap (Finsupp.single x 1) y = (Nat.card (X.ModuliSpace x y) : ZMod 2) := by
  classical
  have hs : (Function.support fun y => Finsupp.single y
      ((Nat.card (X.ModuliSpace x y) : ℕ) : ZMod 2)) ⊆ h.toFinset := by
    intro z hz
    simpa using fun e => hz (by simp [e])
  rw [X.chainMap_single, finsum_eq_sum_of_support_subset _ hs, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ite_eq_left_iff.2 fun hy => (not_not.1 hy).symm

/-- A class with infinitely many odd counts out of it goes to zero: the stated default. -/
theorem chainMap_single_eq_zero_of_infinite {x : a.CriticalClass}
    (h : {y | ((Nat.card (X.ModuliSpace x y) : ℕ) : ZMod 2) ≠ 0}.Infinite) :
    X.chainMap (Finsupp.single x 1) = 0 := by
  rw [X.chainMap_single]
  refine finsum_of_infinite_support fun hf => h (hf.subset fun y hy => ?_)
  simpa using hy

/-- A moduli space has one point when there is an instanton and all are isomorphic. -/
theorem card_moduliSpace_eq_one {x : a.CriticalClass} {y : b.CriticalClass}
    (T₀ : X.ZeroInstanton x y)
    (h : ∀ T T' : X.ZeroInstanton x y, ∃ τ, T.1.1.IsIso T'.1.1 τ) :
    Nat.card (X.ModuliSpace x y) = 1 := by
  have : Subsingleton (X.ModuliSpace x y) :=
    ⟨fun p q => Quot.induction_on₂ p q fun T T' => Quot.sound (h T T')⟩
  have : Nonempty (X.ModuliSpace x y) := ⟨Quot.mk _ T₀⟩
  exact Nat.card_unique

/-- A moduli space without instantons of index zero has no points. -/
theorem card_moduliSpace_eq_zero {x : a.CriticalClass} {y : b.CriticalClass}
    (h : IsEmpty (X.ZeroInstanton x y)) : Nat.card (X.ModuliSpace x y) = 0 := by
  have : IsEmpty (X.ModuliSpace x y) := ⟨fun p => Quot.inductionOn p fun T => h.false T⟩
  exact Nat.card_of_isEmpty

/-- If the instantons of index zero out of `x` all end at `y` and all are isomorphic, and there
is one, then `x` goes to `y`: a single instanton counts once. -/
theorem chainMap_single_eq_single {x : a.CriticalClass} {y : b.CriticalClass}
    (T₀ : X.ZeroInstanton x y)
    (h : ∀ T T' : X.ZeroInstanton x y, ∃ τ, T.1.1.IsIso T'.1.1 τ)
    (h' : ∀ z, z ≠ y → IsEmpty (X.ZeroInstanton x z)) :
    X.chainMap (Finsupp.single x 1) = Finsupp.single y 1 := by
  rw [X.chainMap_single, finsum_eq_single _ y fun z hz => by
    simp [X.card_moduliSpace_eq_zero (h' z hz)]]
  simp [X.card_moduliSpace_eq_one T₀ h]

/-- If all counts are even the map of chains is zero. -/
theorem chainMap_eq_zero_of_forall_count
    (h : ∀ x y, ((Nat.card (X.ModuliSpace x y) : ℕ) : ZMod 2) = 0) : X.chainMap = 0 :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
    simp [X.chainMap_single, h]

/-- Without instantons of index zero the map of chains is zero. -/
theorem chainMap_eq_zero
    (h : ∀ T : X.Triple, X.IsInstanton T → ¬ X.HasIndex T 0) : X.chainMap = 0 :=
  X.chainMap_eq_zero_of_forall_count fun x y => by
    have : IsEmpty (X.ZeroInstanton x y) := ⟨fun T => h T.1 T.2.1 T.2.2.1⟩
    simp [X.card_moduliSpace_eq_zero this]

/-! ### The map on homology -/

/-- A count that commutes with the differentials takes cycles to cycles. -/
theorem chainMap_mem_cycles
    (h : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap) {z : a.Chain}
    (hz : z ∈ a.cycles) : X.chainMap z ∈ b.cycles := by
  have hz' : a.differential z = 0 := hz
  have e : X.chainMap (a.differential z) = b.differential (X.chainMap z) :=
    LinearMap.congr_fun h z
  exact e.symm.trans (by rw [hz', map_zero])

/-- If the map of chains takes cycles to cycles and boundaries to boundaries, the map on homology
takes the class of a cycle to the class of its image. -/
theorem inducedMap_mk (hc : a.cycles ≤ b.cycles.comap X.chainMap)
    (hb : LinearMap.range a.differential ≤ (LinearMap.range b.differential).comap X.chainMap)
    (z : a.cycles) :
    X.inducedMap (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨X.chainMap z.1, hc z.2⟩ :=
  LinearMap.congr_fun (dif_pos ⟨hc, hb⟩ : X.inducedMap = _) (Submodule.Quotient.mk z)

/-- If the map of chains is a chain map, the map on homology takes the class of a cycle to the
class of its image. -/
theorem inducedMap_mk_of_comm
    (h : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap) (z : a.cycles) :
    X.inducedMap (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨X.chainMap z.1, X.chainMap_mem_cycles h z.2⟩ :=
  X.inducedMap_mk (fun _ hz => X.chainMap_mem_cycles h hz)
    (by rintro _ ⟨u, rfl⟩; exact ⟨X.chainMap u, (LinearMap.congr_fun h u).symm⟩) z

/-- The map on homology is zero, by default, if some cycle goes to a chain that is no cycle. -/
theorem inducedMap_eq_zero_of_cycle {z : a.Chain} (hz : z ∈ a.cycles)
    (h : X.chainMap z ∉ b.cycles) : X.inducedMap = 0 :=
  dif_neg fun hc => h (hc.1 hz)

/-- The map on homology is zero, by default, if some boundary goes to a chain that is no
boundary. -/
theorem inducedMap_eq_zero_of_boundary {z : a.Chain} (hz : z ∈ LinearMap.range a.differential)
    (h : X.chainMap z ∉ LinearMap.range b.differential) : X.inducedMap = 0 :=
  dif_neg fun hc => h (hc.2 hz)

/-- If the map of chains is zero, so is the map on homology. -/
theorem inducedMap_eq_zero (h : X.chainMap = 0) : X.inducedMap = 0 := by
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    exact (X.inducedMap_mk_of_comm (by simp [h]) z).trans <|
      (Submodule.Quotient.mk_eq_zero _).2 ⟨0, by simp [h]⟩

variable {X}

/-- A regular cobordism induces its map on homology and no other. -/
theorem existsUnique_inducesMap (hg : X.IsGoodUpTo 1) : ∃! f, X.InducesMap f :=
  ⟨_, ⟨hg, rfl⟩, fun _ hf => hf.2.symm⟩

/-- An induced map sends the class of a cycle to the class of any cycle equal to its image under
the map of chains, if this is a chain map. -/
theorem InducesMap.apply_mk {f : a.homology →ₗ[ZMod 2] b.homology} (hf : X.InducesMap f)
    (h : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
    (z : a.cycles) (y : b.cycles) (hy : X.chainMap z.1 = y.1) :
    f (Submodule.Quotient.mk z) = Submodule.Quotient.mk y := by
  rw [← hf.2]
  exact (X.inducedMap_mk_of_comm h z).trans (congrArg Submodule.Quotient.mk (Subtype.ext hy))

/-- A linear map is induced by a regular cobordism whose map of chains is a chain map exactly if it
sends the class of each cycle to the class of its image. -/
theorem inducesMap_iff_of_comm (hg : X.IsGoodUpTo 1)
    (h : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
    {f : a.homology →ₗ[ZMod 2] b.homology} :
    X.InducesMap f ↔ ∀ (z : a.cycles) (y : b.cycles), X.chainMap z.1 = y.1 →
      f (Submodule.Quotient.mk z) = Submodule.Quotient.mk y := by
  refine ⟨fun hf => hf.apply_mk h, fun hf => ⟨hg, LinearMap.ext fun q => ?_⟩⟩
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    exact (X.inducedMap_mk_of_comm h z).trans
      (hf z ⟨X.chainMap z.1, X.chainMap_mem_cycles h z.2⟩ rfl).symm

/-- Chain homotopic maps of chains induce the same map: if on cycles the two differ by boundaries,
the induced maps agree. -/
theorem InducesMap.eq_of_homologous
    {Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₅ U₅ w₅}
    {f g : a.homology →ₗ[ZMod 2] b.homology} (hf : X.InducesMap f) (hg : Y.InducesMap g)
    (hX : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
    (hY : Y.chainMap ∘ₗ a.differential = b.differential ∘ₗ Y.chainMap)
    (h : ∀ z ∈ a.cycles, X.chainMap z - Y.chainMap z ∈ LinearMap.range b.differential) :
    f = g := by
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    refine (hf.apply_mk hX z ⟨X.chainMap z.1, X.chainMap_mem_cycles hX z.2⟩ rfl).trans
      (Eq.trans ?_ (hg.apply_mk hY z ⟨Y.chainMap z.1, Y.chainMap_mem_cycles hY z.2⟩ rfl).symm)
    exact (Submodule.Quotient.eq _).2 (h z.1 z.2)

/-- A chain homotopy between the maps of chains gives equal maps on homology. -/
theorem InducesMap.eq_of_homotopy
    {Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₅ U₅ w₅}
    {f g : a.homology →ₗ[ZMod 2] b.homology} (hf : X.InducesMap f) (hg : Y.InducesMap g)
    (hX : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
    (hY : Y.chainMap ∘ₗ a.differential = b.differential ∘ₗ Y.chainMap)
    (K : a.Chain →ₗ[ZMod 2] b.Chain)
    (h : X.chainMap - Y.chainMap = b.differential ∘ₗ K + K ∘ₗ a.differential) : f = g := by
  refine hf.eq_of_homologous hg hX hY fun z hz => ⟨K z, ?_⟩
  have e : X.chainMap z - Y.chainMap z = b.differential (K z) + K (a.differential z) :=
    LinearMap.congr_fun h z
  rw [e, show a.differential z = 0 from hz, map_zero, add_zero]

/-- A regular cobordism without instantons of index zero induces zero and nothing else. -/
theorem inducesMap_iff_eq_zero (hg : X.IsGoodUpTo 1)
    (h : ∀ T : X.Triple, X.IsInstanton T → ¬ X.HasIndex T 0)
    {f : a.homology →ₗ[ZMod 2] b.homology} : X.InducesMap f ↔ f = 0 := by
  rw [InducesMap, X.inducedMap_eq_zero (X.chainMap_eq_zero h), and_iff_right hg, eq_comm]

/-- The identity on chains, up to boundaries on cycles, induces the identity. -/
theorem InducesMap.eq_id
    {Z : CylinderCobordism a.metric a.perturbation a.metric a.perturbation S₅ U₅ w₅}
    {f : a.homology →ₗ[ZMod 2] a.homology} (hf : Z.InducesMap f)
    (hZ : Z.chainMap ∘ₗ a.differential = a.differential ∘ₗ Z.chainMap)
    (h : ∀ z ∈ a.cycles, Z.chainMap z - z ∈ LinearMap.range a.differential) :
    f = LinearMap.id := by
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    exact (hf.apply_mk hZ z ⟨Z.chainMap z.1, Z.chainMap_mem_cycles hZ z.2⟩ rfl).trans
      ((Submodule.Quotient.eq _).2 (h z.1 z.2))

/-- If on cycles the map of chains of `Z` is that of `Y` after that of `X` up to boundaries, the
map of `Z` is the composite. -/
theorem InducesMap.eq_comp
    {Y : CylinderCobordism b.metric b.perturbation c.metric c.perturbation S₅ U₅ w₅}
    {Z : CylinderCobordism a.metric a.perturbation c.metric c.perturbation S₆ U₆ w₆}
    {f : a.homology →ₗ[ZMod 2] b.homology} {g : b.homology →ₗ[ZMod 2] c.homology}
    {e : a.homology →ₗ[ZMod 2] c.homology} (hf : X.InducesMap f) (hg : Y.InducesMap g)
    (he : Z.InducesMap e)
    (hX : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
    (hY : Y.chainMap ∘ₗ b.differential = c.differential ∘ₗ Y.chainMap)
    (hZ : Z.chainMap ∘ₗ a.differential = c.differential ∘ₗ Z.chainMap)
    (h : ∀ z ∈ a.cycles,
      Z.chainMap z - Y.chainMap (X.chainMap z) ∈ LinearMap.range c.differential) :
    e = g ∘ₗ f := by
  refine LinearMap.ext fun q => ?_
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    have ef := hf.apply_mk hX z ⟨X.chainMap z.1, X.chainMap_mem_cycles hX z.2⟩ rfl
    have eg := hg.apply_mk hY ⟨X.chainMap z.1, X.chainMap_mem_cycles hX z.2⟩
      ⟨Y.chainMap (X.chainMap z.1), Y.chainMap_mem_cycles hY (X.chainMap_mem_cycles hX z.2)⟩ rfl
    refine (he.apply_mk hZ z ⟨Z.chainMap z.1, Z.chainMap_mem_cycles hZ z.2⟩ rfl).trans
      (Eq.trans ?_ ((congrArg g ef).trans eg).symm)
    exact (Submodule.Quotient.eq _).2 (h z.1 z.2)

end CylinderCobordism

/-- Data of a foam induce exactly one map: their choices are good. -/
theorem CobordismData.existsUnique_inducesMap {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀}
    {b : SharpData K₁} (D : CobordismData F a b) : ∃! f, D.InducesMap f :=
  CylinderCobordism.existsUnique_inducesMap D.goodCobordism.2.1

end InstantonWeb
