import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Unframed
import Canon.Lemmas.Topology.Conical.WithWalls

/-!
# Manifolds with walls are conically smooth stratified spaces

The members of a family of manifolds with walls are conically smooth stratified spaces in the sense
of Ayala, Francis and Tanaka: their strata are the walls and their complement, and their charts are
the smooth parametrisations by Euclidean spaces off the walls, and by basics `ℝ² × C(s)` at the
walls, where `s` is the set of the sides on which there are points.  The isomorphisms of such
families are isomorphisms of conically smooth stratified spaces.  The converse is false: a conically
smooth isomorphism may be bent along a wall.

## Main definitions

* `HigherFusion.WalledFamily.IsManifold.member`: the members as conically smooth stratified spaces.

## Main results

* `HigherFusion.WalledFamily.IsManifold.existsUnique_conicallySmoothStructure`
* `HigherFusion.WalledFamily.IsManifold.exists_homeomorph`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open OpenCone (height)

/-- Off the walls the standard manifolds are open, and the walls are closed. -/
theorem isOpen_diff_of_mem_wallModels {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) :
    IsOpen (m.1 \ m.2) ∧ IsClosed m.2 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp [isOpen_Ioi, isOpen_Iio, ← compl_eq_univ_sdiff]

/-- A standard manifold with a wall consists of the wall and of its sides. -/
theorem mem_range_height_iff_of_mem_wallModels {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels) {h : ℝ} :
    h ∈ range (height (s := {k | ((k : ℤ) : ℝ) ∈ m.1})) ↔ h ∈ m.1 := by
  rw [OpenCone.mem_range_height_iff]
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp [← le_antisymm_iff]

/-- The standard manifolds with walls are basics near each of their points. -/
theorem exists_coordinates_of_mem_wallModels {m : Set ℝ × Set ℝ} (hm : m ∈ wallModels)
    {c : Fin 3 → ℝ} (hc : c 2 ∈ m.1) :
    ∃ (n : ℕ) (s : Set ℤˣ) (l : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin n) × ℝ)
      (l' : EuclideanSpace ℝ (Fin n) × ℝ → Fin 3 → ℝ), ContDiff ℝ ∞ l ∧ ContDiff ℝ ∞ l' ∧
        (∀ a, l' (l a) = a) ∧ (∀ a, a.2 ∈ range (height (s := s)) → l (l' a) = a) ∧
          (l c).2 = 0 ∧ (∀ᶠ a in 𝓝 c, a 2 ∈ m.1 ↔ (l a).2 ∈ range (height (s := s))) ∧
            ((∀ a, a 2 ∈ m.2 ↔ (l a).2 = 0) ∨ s = ∅ ∧ ∀ᶠ a in 𝓝 c, a 2 ∉ m.2) := by
  by_cases hc' : c 2 ∈ m.2
  · have hm₂ : m.2 = {0} := by
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [absurd hc' (notMem_empty _), rfl, rfl, rfl, rfl]
    refine ⟨2, {k | ((k : ℤ) : ℝ) ∈ m.1}, fun a => (WithLp.toLp 2 (Fin.init a), a 2),
      fun a => Fin.snoc (α := fun _ => ℝ) a.1 a.2, ?_, ?_, fun a => Fin.snoc_init_self a,
        fun a _ => ?_, by simpa [hm₂] using hc',
          .of_forall fun a => (mem_range_height_iff_of_mem_wallModels hm).symm,
          .inl fun a => by rw [hm₂]; rfl⟩
    · exact (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => contDiff_apply ℝ ℝ _)).prodMk
        (contDiff_apply ℝ ℝ 2)
    · refine contDiff_pi.2 fun i => i.lastCases ?_ fun i => ?_
      · simp only [Fin.snoc_last]
        fun_prop
      · simp only [Fin.snoc_castSucc]
        fun_prop
    · exact Prod.ext (by simp) (Fin.snoc_last (α := fun _ => ℝ) a.2 a.1)
  · obtain ⟨h, h'⟩ := isOpen_diff_of_mem_wallModels hm
    have h₂ : ContinuousAt (fun a : Fin 3 → ℝ => a 2) c := (continuous_apply 2).continuousAt
    refine ⟨3, ∅, fun a => (WithLp.toLp 2 a, 0), fun a => a.1, ?_, ?_, fun _ => rfl, fun a ha => ?_,
      rfl, ?_, .inr ⟨rfl, h₂.eventually (h'.isOpen_compl.mem_nhds hc')⟩⟩
    · fun_prop
    · fun_prop
    · obtain ⟨h₁, h₂⟩ := OpenCone.mem_range_height_iff.1 ha
      exact Prod.ext rfl (le_antisymm (h₂.resolve_left (notMem_empty _))
        (h₁.resolve_left (notMem_empty _)))
    · filter_upwards [h₂.eventually (h.mem_nhds ⟨hc, hc'⟩)] with a ha
      exact iff_of_true ha.1 ⟨OpenCone.apex, rfl⟩

namespace WalledFamily

variable {Q : ParameterSpace} (W : WalledFamily Q) {B : Set Q.Point} (b : Q.Point)

/-- The points of the member of the family over the parameter `b`. -/
def points : Set (Fin W.dim → ℝ) := {y | (y, b) ∈ W.space}

/-- The points of its walls. -/
def walls : Set (W.points b) := {y | (y.1, b) ∈ W.wall}

variable {W b}

/-- A member of the family has charts in all neighbourhoods of its points. -/
theorem IsManifold.exists_chart (hW : W.IsManifold B) (y : W.points b) :
    ∃ (n : ℕ) (s : Set ℤˣ) (φ : (Fin W.dim → ℝ) → EuclideanSpace ℝ (Fin n) × ℝ)
      (κ : EuclideanSpace ℝ (Fin n) × ℝ → Fin W.dim → ℝ), (φ y).2 = 0 ∧
        (∀ᶠ z in 𝓝 y.1, ContDiffAt ℝ ∞ φ z) ∧ (∀ᶠ a in 𝓝 (φ y), ContDiffAt ℝ ∞ κ a) ∧
          (∀ᶠ a in 𝓝 (φ y), a.2 ∈ range (height (s := s)) → φ (κ a) = a) ∧
            (∀ᶠ z in 𝓝 y.1, z ∈ W.points b ↔ (φ z).2 ∈ range (height (s := s)) ∧ κ (φ z) = z) ∧
              ((∀ᶠ z : W.points b in 𝓝 y, z ∈ W.walls b ↔ (φ z).2 = 0) ∨
                s = ∅ ∧ ∀ᶠ z : W.points b in 𝓝 y, z ∉ W.walls b) := by
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt _ y.2
  have hb : ContDiff ℝ ∞ fun z : Fin W.dim → ℝ => (z, Q.vec b) := by fun_prop
  have hb' : ContDiff ℝ ∞ fun z : Fin 3 → ℝ => (z, Q.vec b) := by fun_prop
  have hφ : ∀ᶠ z in 𝓝 y.1, ContDiffAt ℝ ∞ (fun z => φ (z, Q.vec b)) z :=
    (hb.continuous.continuousAt.eventually h.contDiffAt).mono fun z hz => hz.comp z hb.contDiffAt
  have hκ : ∀ᶠ a in 𝓝 (φ (y, Q.vec b)), ContDiffAt ℝ ∞ (fun a => κ (a, Q.vec b)) a :=
    (hb'.continuous.continuousAt.eventually h.contDiffAt_symm).mono fun z hz =>
      hz.comp z hb'.contDiffAt
  have hinv : ∀ᶠ a in 𝓝 (φ (y, Q.vec b)), φ (κ (a, Q.vec b), Q.vec b) = a :=
    hb'.continuous.continuousAt.eventually h.left_inv
  have hc : ContinuousAt (fun z => (z, b)) y.1 := by fun_prop
  have hB : b ∈ B := (h.mem_space.self_of_nhds.1 y.2).1
  have hS : ∀ᶠ z in 𝓝 y.1, z ∈ W.points b ↔ φ (z, Q.vec b) 2 ∈ m.1 ∧
      κ (φ (z, Q.vec b), Q.vec b) = z := (hc.eventually h.mem_space).mono fun z hz => by
    exact hz.trans (and_iff_right hB)
  have hw : ∀ᶠ z : W.points b in 𝓝 y, z ∈ W.walls b ↔ φ (z, Q.vec b) 2 ∈ m.2 := by
    filter_upwards [(hc.comp continuous_subtype_val.continuousAt).eventually h.mem_wall] with z hz
    exact hz.trans (and_iff_right z.2)
  obtain ⟨n, s, l, l', hl, hl', hll', hl'l, h₀, hm₁, hm₂⟩ :=
    exists_coordinates_of_mem_wallModels h.mem_wallModels (hS.self_of_nhds.1 y.2).1
  have hφc := hφ.self_of_nhds.continuousAt
  have hl'c : Tendsto l' (𝓝 (l (φ (y, Q.vec b)))) (𝓝 (φ (y, Q.vec b))) :=
    hl'.continuous.tendsto' _ _ (hll' _)
  refine ⟨n, s, fun z => l (φ (z, Q.vec b)), fun a => κ (l' a, Q.vec b), h₀, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.mono fun z hz => hl.contDiffAt.comp z hz
  · exact (hl'c.eventually hκ).mono fun a ha => ha.comp a hl'.contDiffAt
  · exact (hl'c.eventually hinv).mono fun a ha hr => (congrArg l ha).trans (hl'l a hr)
  · filter_upwards [hS, hφc.eventually hm₁] with z hz hz'
    rw [hz, hz', hll']
  · refine hm₂.imp (fun h => ?_) fun ⟨hs, h⟩ => ⟨hs, ?_⟩
    · exact hw.mono fun z hz => hz.trans (h _)
    · filter_upwards [hw, (hφc.comp continuous_subtype_val.continuousAt).eventually h] with z hz hz'
      exact hz.not.2 hz'

/-- The walls of a member are closed. -/
theorem IsManifold.isClosed_walls (hW : W.IsManifold B) (b : Q.Point) : IsClosed (W.walls b) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  obtain ⟨n, s, φ, κ, h₀, -, -, -, -, h | ⟨-, h⟩⟩ := hW.exists_chart y
  · exact absurd (h.self_of_nhds.2 h₀) hy
  · exact h

/-- The members have charts in all neighbourhoods of their points. -/
theorem IsManifold.exists_mem_wallCharts (hW : W.IsManifold B) (y : W.points b)
    {O : Set (W.points b)} (hO : O ∈ 𝓝 y) :
    ∃ φ ∈ wallCharts (hW.isClosed_walls b), y ∈ range φ.map ∧ range φ.map ⊆ O :=
  let ⟨_, _, _, _, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hW.exists_chart y
  Topology.exists_mem_wallCharts h₀ h₁ h₂ h₃ h₄ h₅ hO

/-- **The members of a family of manifolds with walls are conically smooth stratified spaces**: the
smooth parametrisations by basics belong to exactly one conically smooth structure. -/
theorem IsManifold.existsUnique_conicallySmoothStructure (hW : W.IsManifold B) (b : Q.Point) :
    ∃! a : ConicallySmoothStructure (StratifiedSpace.withWalls (hW.isClosed_walls b)),
      wallCharts (hW.isClosed_walls b) ⊆ a.charts :=
  existsUnique_wallCharts_subset fun y _ hO => hW.exists_mem_wallCharts y hO

/-- The member over the parameter `b` as a conically smooth stratified space. -/
def IsManifold.member (hW : W.IsManifold B) (b : Q.Point) : ConicallySmoothStratifiedSpace :=
  ⟨_, (hW.existsUnique_conicallySmoothStructure b).choose⟩

/-- A smooth map over the parameters is smooth on every member. -/
theorem IsSmoothMap.contDiffOn_points {W' : WalledFamily Q} {C : Set Q.Point}
    {f : Q.Points W.dim → Fin W'.dim → ℝ} (hf : W.IsSmoothMap W' id C f) (hb : b ∈ C) :
    ContDiffOn ℝ ∞ (fun y => f (y, b)) (W.points b) := by
  have h (y : Fin W.dim → ℝ) : Q.ofVec (y, Q.vec b) = (y, b) := Prod.ext rfl (Q.retract_vec b)
  refine (hf.contDiffOn.comp (f := fun y => (y, Q.vec b)) (by fun_prop) fun y hy => ?_).congr
    fun y _ => congrArg f (h y).symm
  exact (congrArg (· ∈ {w ∈ W.space | w.2 ∈ C}) (h y)).mpr ⟨hy, hb⟩

/-- **The isomorphisms of families of manifolds with walls are isomorphisms of conically smooth
stratified spaces** on every member. -/
theorem IsManifold.exists_homeomorph {W' : WalledFamily Q} {C : Set Q.Point} (hW : W.IsManifold B)
    (hW' : W'.IsManifold B) {f : Q.Points W.dim → Fin W'.dim → ℝ}
    {g : Q.Points W'.dim → Fin W.dim → ℝ} (hf : W.IsSmoothMap W' id C f)
    (hg : W'.IsSmoothMap W id C g) (hgf : ∀ w ∈ W.space, w.2 ∈ C → g (f w, w.2) = w.1)
    (hfg : ∀ w ∈ W'.space, w.2 ∈ C → f (g w, w.2) = w.1) (hb : b ∈ C) :
    ∃ e : (hW.member b).carrier ≃ₜ (hW'.member b).carrier,
      (∀ y, (e y).1 = f (y.1, b)) ∧ IsConicallySmoothMap e ∧ IsConicallySmoothMap e.symm := by
  have hfc := hf.contDiffOn_points hb
  have hgc := hg.contDiffOn_points hb
  let e : W.points b ≃ₜ W'.points b :=
    { toFun := fun y => ⟨f (y, b), hf.mapsTo _ y.2 hb⟩
      invFun := fun y => ⟨g (y, b), hg.mapsTo _ y.2 hb⟩
      left_inv := fun y => Subtype.ext (hgf _ y.2 hb)
      right_inv := fun y => Subtype.ext (hfg _ y.2 hb)
      continuous_toFun := hfc.continuousOn.domRestrict.subtype_mk _
      continuous_invFun := hgc.continuousOn.domRestrict.subtype_mk _ }
  have he (y : W.points b) : e y ∈ W'.walls b ↔ y ∈ W.walls b := by
    refine ⟨fun h => ?_, fun h => hf.mapsTo_wall _ h hb⟩
    exact (congrArg (fun z => (z, b) ∈ W.wall) (hgf _ y.2 hb)).mp (hg.mapsTo_wall _ h hb)
  have hcov {W : WalledFamily Q} (hW : W.IsManifold B) (y : W.points b) :
      ∃ φ ∈ wallCharts (hW.isClosed_walls b), y ∈ range φ.map :=
    (hW.exists_mem_wallCharts y univ_mem).imp fun φ h => ⟨h.1, h.2.1⟩
  refine ⟨e, fun _ => rfl, isConicallySmoothMap_of_contDiffOn
    (hW.existsUnique_conicallySmoothStructure b).choose_spec.1
    (hW'.existsUnique_conicallySmoothStructure b).choose_spec.1 (hcov hW) hfc hgc e
      (fun _ => rfl) (fun _ => rfl) he, isConicallySmoothMap_of_contDiffOn
    (hW'.existsUnique_conicallySmoothStructure b).choose_spec.1
    (hW.existsUnique_conicallySmoothStructure b).choose_spec.1 (hcov hW') hgc hfc e.symm
      (fun _ => rfl) (fun _ => rfl) fun y => ?_⟩
  rw [← he, e.apply_symm_apply]

end WalledFamily

end HigherFusion
