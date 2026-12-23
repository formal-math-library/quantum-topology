/-
Cells of structured manifolds in other linear placements.
-/
import Canon.Lemmas.Bordism.Torus.StructuredTransport

/-!
# Cells in other linear placements

The cell of a structured manifold `N` of a vector space places `N` by linear coordinates of that
space.  Every other vertex that is the image of `N` under a linear placement lies in the same path
component.

## Main definitions

* `FurtherTheorems.TorusFrames.linearModel`: the path between two linear placements.

## Main results

* `FurtherTheorems.TorusFrames.piZero_mk_eq_cell_of_graph`: the recognition of cells.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord
open scoped ContDiff

namespace FurtherTheorems.TorusFrames

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n m r a b : ℕ} {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The path between the placements of a structured manifold by two linear maps. -/
def linearModel (N : StructuredSubset F E n V) (f : V →L[ℝ] (Fin (1 + 1) → ℝ))
    (A B : V →L[ℝ] (Fin m → ℝ))
    (h : ∀ (p : ℝ) (v : V), (1 - p) • A v + p • B v = 0 → f v = 0 → v = 0) :
    Model F E n m (1 + 1) V where
  M := N.carrier
  isSubmanifold := N.isSubmanifold
  map z := (((1 - z.2) • A + z.2 • B).prod f) z.1
  contDiff := (((contDiff_const.sub contDiff_snd).smul (A.contDiff.comp contDiff_fst)).add
    (contDiff_snd.smul (B.contDiff.comp contDiff_fst))).prodMk (f.contDiff.comp contDiff_fst)
  immersive v _ p _ := by
    rw [show (fun w => (((1 - (w, p).2) • A + (w, p).2 • B).prod f) (w, p).1) =
      ((1 - p) • A + p • B).prod f from rfl, ContinuousLinearMap.fderiv, injective_iff_map_eq_zero]
    exact fun w hw => h p w (congrArg Prod.fst hw) (congrArg Prod.snd hw)
  injOn p _ := by
    refine Injective.injOn ((injective_iff_map_eq_zero (((1 - p) • A + p • B).prod f)).2 ?_)
    exact fun w hw => h p w (congrArg Prod.fst hw) (congrArg Prod.snd hw)
  base z := N.base z.1
  continuous_base := N.continuous_base.comp continuous_fst
  triv z := N.triv z.1
  continuous_triv := N.continuous_triv.comp continuous_fst

variable {N : StructuredSubset F E n V} {f : V →L[ℝ] (Fin (1 + 1) → ℝ)}
  {A B : V →L[ℝ] (Fin m → ℝ)}
  {h : ∀ (p : ℝ) (v : V), (1 - p) • A v + p • B v = 0 → f v = 0 → v = 0}

theorem fderiv_linearModel_map (v : V) (p : ℝ) :
    fderiv ℝ (fun w => (linearModel N f A B h).map (w, p)) v = ((1 - p) • A + p • B).prod f :=
  (((1 - p) • A + p • B).prod f).fderiv

/-- The graph of a linear placement. -/
def placedGraph (N : StructuredSubset F E n V) (f : V →L[ℝ] (Fin (1 + 1) → ℝ))
    (A : V →L[ℝ] (Fin m → ℝ)) (I : Cuts a b) : Set (GraphInf F E (1 + 1) 0) :=
  {z | ∃ (v : N.carrier) (u : tangentSpace N.carrier (v : V)), I.InBox (f v) ∧
    z = (((extendZero m (A v), f v, ExtSimplex.vertex 0), (extendZero m (A u), f u)), N.total v u)}

theorem graph_linearModel {I : Cuts a b} (p : Icc (0 : ℝ) 1) :
    (linearModel N f A B h).graph I (fun _ => p.1) (fun _ => p.2) =
      placedGraph N f ((1 - p.1) • A + p.1 • B) I := by
  ext z
  constructor
  · rintro ⟨v, s, u, hs, rfl⟩
    refine ⟨v, u, (I.mem_boxFamily_iff _ s).1 hs, ?_⟩
    rw [fderiv_linearModel_map, ExtSimplex.eq_vertex_zero s]
    rfl
  · rintro ⟨v, u, hs, rfl⟩
    refine ⟨v, ExtSimplex.vertex 0, u, (I.mem_boxFamily_iff _ _).2 hs, ?_⟩
    rw [fderiv_linearModel_map]
    rfl

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [FiniteDimensional ℝ V]

/-- The two ends of a path of placements lie in one path component. -/
theorem exists_piZero_mk_eq (h : ∀ (p : ℝ) (v : V), (1 - p) • A v + p • B v = 0 → f v = 0 → v = 0)
    {I : Cuts a b} (hI : N.Fits f I) : ∃ p q : Cell (PBordStrGamma F E n (1 + 1)) 1 a b,
      p.1 = (I, fun _ => placedGraph N f A I) ∧ q.1 = (I, fun _ => placedGraph N f B I) ∧
        SSet.π₀.mk p = SSet.π₀.mk q := by
  let M := linearModel N f A B h
  have hM : ∀ p : Icc (0 : ℝ) 1, M.Fits I fun _ => p.1 := fun p => by
    obtain ⟨⟨K, hKM, hK, hbox⟩, ht⟩ := hI
    refine ⟨⟨K, hKM, hK, fun v hv s hs => hbox v hv ((I.mem_boxFamily_iff _ s).1 hs)⟩,
      fun i j v hv s hs ha hb w => ?_⟩
    obtain ⟨u, hu, hui⟩ := ht i j v hv ((I.mem_boxFamily_iff _ s).1 hs)
      (by simpa [Cuts.left, ExtSimplex.eq_vertex_zero s] using! ha)
      (by simpa [Cuts.right, ExtSimplex.eq_vertex_zero s] using! hb) w
    exact ⟨u, hu, fun i' hi' => by rw [fderiv_linearModel_map, ← hui i' hi', f.fderiv]; rfl⟩
  have hE : M.Fits (fun i => IntSimplex.segment (I i) (I i)) Model.edgeParam := by
    obtain ⟨⟨K, hKM, hK, hbox⟩, ht⟩ := hI.toHomotopy
    refine ⟨⟨K, hKM, hK, fun v hv s hs =>
        hbox ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩ v hv hs⟩,
      fun i j v hv s hs ha hb w => ?_⟩
    obtain ⟨u, hu, hui⟩ := ht ⟨Model.edgeParam s.1, Model.edgeParam_mem _⟩ i j v hv hs ha hb w
    exact ⟨u, hu, fun i' hi' => by rw [fderiv_linearModel_map, ← hui i' hi', f.fderiv]; rfl⟩
  refine ⟨M.cell I 0 (hM 0), M.cell I 1 (hM 1), Prod.ext rfl (funext fun _ => ?_),
    Prod.ext rfl (funext fun _ => ?_), M.piZero_mk_cell_zero_eq hE _ _⟩
  · exact (graph_linearModel 0).trans (by simp)
  · exact (graph_linearModel 1).trans (by simp)

/-- **Another linear placement** of a structured manifold gives a vertex in the path component of
its cell. -/
theorem piZero_mk_eq_cell_of_graph (hA : ∀ v, A v = 0 → f v = 0 → v = 0) {I : Cuts a b}
    (hI : N.Fits f I) {p : Cell (PBordStrGamma F E n (1 + 1)) 1 a b}
    (hp : p.1 = (I, fun _ => placedGraph N f A I)) :
    SSet.π₀.mk p = SSet.π₀.mk (N.cell f f.contDiff I hI) := by
  let R := Module.finrank ℝ V
  let c : V →L[ℝ] Fin R → ℝ := (StructuredSubset.coords V : V →L[ℝ] Fin R → ℝ)
  have hc : ∀ {t : ℝ} {v : V}, t • c v = 0 → t = 0 ∨ v = 0 := fun {t v} h =>
    (smul_eq_zero.1 h).imp_right fun h => (StructuredSubset.coords V).map_eq_zero_iff.1 h
  -- the coordinates far to the right
  let T := m + R + R
  let Q : V →L[ℝ] Fin T → ℝ := (placeCLM R T (m + R)).comp c
  have hpad : ∀ {l : ℕ} (L : V →L[ℝ] Fin l → ℝ), l ≤ T →
      placedGraph N f ((padCLM l T).comp L) I = placedGraph N f L I := fun L hl => by
    simp only [placedGraph, ContinuousLinearMap.comp_apply, extendZero_padCLM hl]
  obtain ⟨p₁, q₁, hp₁, hq₁, e₁⟩ := exists_piZero_mk_eq (A := (padCLM m T).comp A) (B := Q)
    (fun t v hv hfv => by
      obtain ⟨h₁, h₂⟩ := smul_padCLM_add_smul_placeCLM_eq_zero (Nat.le_add_right m R) le_rfl hv
      rcases hc h₂ with rfl | h₂
      · exact hA v (by simpa using h₁) hfv
      · exact h₂) hI
  obtain ⟨p₂, q₂, hp₂, hq₂, e₂⟩ := exists_piZero_mk_eq (A := (padCLM R T).comp c) (B := Q)
    (fun t v hv _ => by
      obtain ⟨h₁, h₂⟩ := smul_padCLM_add_smul_placeCLM_eq_zero (Nat.le_add_left R m) le_rfl hv
      rcases hc h₁ with h₁ | h₁
      · exact (hc h₂).resolve_left (by linarith)
      · exact h₁) hI
  rw [hpad A (by omega)] at hp₁
  rw [hpad c (by omega)] at hp₂
  obtain rfl : p = p₁ := Subtype.ext (hp.trans hp₁.symm)
  obtain rfl : q₁ = q₂ := Subtype.ext (hq₁.trans hq₂.symm)
  refine e₁.trans (e₂.symm.trans (congrArg SSet.π₀.mk (Subtype.ext (hp₂.trans
    (Prod.ext rfl (funext fun _ => ?_))))))
  have hd : ∀ v u : V, fderiv ℝ (fun w => (N.model (fun z => f z.1)
      (f.contDiff.comp contDiff_fst)).map (w, (0 : Icc (0 : ℝ) 1).1)) v u = (c u, f u) :=
    fun v u => Prod.ext (N.fderiv_model_map_fst _ v u _) ((N.fderiv_model_map_snd _ v u _).trans
      (congrArg (fun l => l u) f.fderiv))
  ext z
  constructor
  · rintro ⟨v, u, hs, rfl⟩
    refine ⟨v, ExtSimplex.vertex 0, u, (I.mem_boxFamily_iff _ _).2 hs, ?_⟩
    rw [hd]
    rfl
  · rintro ⟨v, s, u, hs, rfl⟩
    refine ⟨v, u, (I.mem_boxFamily_iff _ s).1 hs, ?_⟩
    rw [hd, ExtSimplex.eq_vertex_zero s]
    rfl

end FurtherTheorems.TorusFrames
