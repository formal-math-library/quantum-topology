import Canon.Lemmas.FloerLinks.Detection.NegativePart.Potential
import Canon.Lemmas.Grid.CubicalTiles.CubeExactness
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Values of cubes seen from the points of a space

Near each point `y` of a space `Y` stands a set `W y` of cubes with a potential on it; when the set
of one point is nested in that of another the potentials have the same changes, and the same values
where the smaller one is grounded on a negative side.  If a path connected space `N` of grounded points carries, in `Y`, the loops of a
space `X` mapped to `Y`, each cube gets a value from each point of `X` that sees it, constant
along paths that see it, with the changes of the potentials and their values on the grounded
points.  So a region that is a product relative to its negative part is exact, with no hypothesis
on its fundamental group.

## Main results

* `FloerLinks.Detection.exists_values_of_loops`: the values in one region.
* `FloerLinks.Detection.exists_isCubeCoboundary_of_labels`: the regions together.
-/

open Set Grid.Cubical

namespace FloerLinks.Detection

variable (lo hi : Vertex) (sheets : Set Square) (neg : Square → Bool)

/-- The cubes through which a square constrains a potential lie in `W`: both cubes for a square
off the sheets, the negative one for a square of a sheet. -/
def SeenIn (W : Set Vertex) (s : Square) : Prop :=
  (s ∈ sheets → s.cubeOn (neg s) ∈ W) ∧ (s ∉ sheets → ∀ up, s.cubeOn up ∈ W)

/-- Two cubes of `W` on the two sides of an inner square off the sheets. -/
def LinkedIn (W : Set Vertex) (c d : Vertex) : Prop :=
  c ∈ W ∧ d ∈ W ∧ ∃ s : Square, s ∉ sheets ∧ s.IsInner lo hi ∧
    ∃ up, c = s.cubeOn up ∧ d = s.cubeOn (!up)

variable {lo hi sheets neg} {A : Square → ℚ} {u v : Vertex → ℚ} {W W' : Set Vertex}

/-- A larger set sees the same squares. -/
theorem SeenIn.mono {s : Square} (h : SeenIn sheets neg W s) (hW : W ⊆ W') :
    SeenIn sheets neg W' s :=
  ⟨fun hs => hW (h.1 hs), fun hs up => hW (h.2 hs up)⟩

/-- A potential on a set is one on a smaller set. -/
theorem isCubeCoboundary_seenIn_mono
    (hu : IsCubeCoboundary lo hi sheets neg A u (SeenIn sheets neg W')) (hW : W ⊆ W') :
    IsCubeCoboundary lo hi sheets neg A u (SeenIn sheets neg W) :=
  fun s hin hs => hu s hin (hs.mono hW)

/-- **Values from a part that carries the loops.** -/
theorem exists_values_of_loops {C X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace N] [PathConnectedSpace X] [PathConnectedSpace N] {U : Y → Set Y}
    (hU : ∀ z, IsOpen (U z)) (hmem : ∀ z, z ∈ U z) (W : Y → Set C) (le : Y → Y → Prop)
    (hle : ∀ y z, le y z → W y ⊆ W z) (rep : Y → C)
    (hrep : ∀ y, rep y ∈ W y) (hsub : ∀ z, ∀ y ∈ U z, le y z)
    (hnest : ∀ z z', (U z ∩ U z').Nonempty → le z z' ∨ le z' z) (u : Y → C → ℚ)
    (hchange : ∀ z z', le z' z → ∀ c ∈ W z', ∀ d ∈ W z', u z' d - u z' c = u z d - u z c)
    {ground : Set Y} (hground : ∀ z z', le z' z → z' ∈ ground → ∀ c ∈ W z', u z' c = u z c)
    (g : C(X, Y)) (f : C(N, X)) (hN : ∀ a, g (f a) ∈ ground)
    (hloop : ∃ o : N, ∀ p : Path (f o) (f o), ∃ q : Path o o,
      (p.map g.continuous).Homotopic (q.map (g.comp f).continuous)) :
    ∃ val : X → C → ℚ,
      (∀ x, ∀ c ∈ W (g x), ∀ d ∈ W (g x), val x d - val x c = u (g x) d - u (g x) c) ∧
      (∀ a, ∀ c ∈ W (g (f a)), val (f a) c = u (g (f a)) c) ∧
      ∀ c x y (p : Path x y), (∀ t, c ∈ W (g (p t))) → val x c = val y c := by
  classical
  let δ : Y → Y → ℚ := fun a b =>
    if h : ∃ z, a ∈ U z ∧ b ∈ U z then u h.choose (rep b) - u h.choose (rep a) else 0
  have hrepU : ∀ z, ∀ a ∈ U z, rep a ∈ W z := fun z a ha => hle _ _ (hsub z a ha) (hrep a)
  have hδ : ∀ z, ∀ a ∈ U z, ∀ b ∈ U z, δ a b = u z (rep b) - u z (rep a) := by
    intro z a ha b hb
    have h : ∃ z, a ∈ U z ∧ b ∈ U z := ⟨z, ha, hb⟩
    obtain ⟨ha', hb'⟩ := h.choose_spec
    simp only [δ, dif_pos h]
    rcases hnest _ z ⟨a, ha', ha⟩ with hW | hW
    · exact hchange _ _ hW _ (hrepU _ _ ha') _ (hrepU _ _ hb')
    · exact (hchange _ _ hW _ (hrepU _ _ ha) _ (hrepU _ _ hb)).symm
  let φ : N → ℚ := fun a => u (g (f a)) (rep (g (f a)))
  obtain ⟨ψ, hψ, hψN⟩ := exists_potential_of_loops hU hmem
    (fun a b => Multiplicative.ofAdd (δ a b))
    (fun z a ha b hb c hc => by
      rw [← ofAdd_add, hδ z a ha b hb, hδ z b hb c hc, hδ z a ha c hc, add_comm,
        sub_add_sub_cancel])
    g f (fun a => Multiplicative.ofAdd (φ a))
    (fun c a b ha hb => by
      rw [← ofAdd_add, hδ (g (f c)) _ ha _ hb]
      simp only [φ, hground _ _ (hsub _ _ ha) (hN a) _ (hrep _),
        hground _ _ (hsub _ _ hb) (hN b) _ (hrep _), add_sub_cancel])
    hloop
  let val : X → C → ℚ := fun x c => (ψ x).toAdd + u (g x) c - u (g x) (rep (g x))
  refine ⟨val, fun x c _ d _ => by simp only [val]; ring, fun a c hc => ?_, fun c x y p hc => ?_⟩
  · simp only [val, φ, hψN, toAdd_ofAdd]
    ring
  -- near each time the value does not change
  have hlocal : IsLocallyConstant fun t : unitInterval => val (p t) c := by
    refine IsLocallyConstant.iff_exists_open _ |>.2 fun t => ?_
    have hopen : IsOpen ((fun s : unitInterval => g (p s)) ⁻¹' U (g (p t))) :=
      (hU _).preimage (g.continuous.comp p.continuous)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen t (hmem _)
    refine ⟨Metric.ball t r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun s hs => ?_⟩
    let q : Path (p t) (p s) :=
      { toFun := fun θ => p.extend (AffineMap.lineMap (t : ℝ) (s : ℝ) (θ : ℝ))
        continuous_toFun :=
          p.continuous_extend.comp (AffineMap.lineMap_continuous.comp continuous_subtype_val)
        source' := by simp
        target' := by simp }
    have hq : ∀ θ, g (q θ) ∈ U (g (p t)) := by
      intro θ
      have hmemI : AffineMap.lineMap (t : ℝ) (s : ℝ) (θ : ℝ) ∈ unitInterval :=
        (convex_Icc (0 : ℝ) 1).lineMap_mem t.2 s.2 θ.2
      show g (p.extend _) ∈ _
      rw [p.extend_apply hmemI]
      refine hball (show _ ∈ Metric.ball t r from ?_)
      rw [Metric.mem_ball, Subtype.dist_eq]
      have := (convex_ball (t : ℝ) r).lineMap_mem (Metric.mem_ball_self hr)
        (show (s : ℝ) ∈ Metric.ball (t : ℝ) r from hs) θ.2
      exact this
    have hs' : g (p s) ∈ U (g (p t)) := q.target ▸ hq 1
    have h₁ := congrArg Multiplicative.toAdd (hψ _ _ _ q hq)
    rw [toAdd_mul, toAdd_ofAdd, hδ _ _ (hmem _) _ hs'] at h₁
    have h₂ := hchange _ _ (hsub _ _ hs') _ (hrep _) _ (hc s)
    simp only [val]
    linarith
  simpa using hlocal.apply_eq_of_preconnectedSpace 0 1

/-- **The regions together.**  Labels of the cubes that agree across squares off the sheets put
the potentials of the regions together. -/
theorem exists_isCubeCoboundary_of_labels {κ : Type*} (label : Vertex → κ)
    (hlabel : ∀ s : Square, s ∉ sheets → s.IsInner lo hi →
      label (s.cubeOn false) = label (s.cubeOn true))
    (h : ∀ i, ∃ G, IsCubeCoboundary lo hi sheets neg A G (SeenIn sheets neg (label ⁻¹' {i}))) :
    ∃ G, IsCubeCoboundary lo hi sheets neg A G fun _ => True := by
  choose G hG using h
  refine ⟨fun c => G (label c) c, fun s hin _ => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · show A s = G (label (s.cubeOn true)) _ - G (label (s.cubeOn false)) _
    rw [hlabel s hs hin]
    exact (hG _ s hin ⟨fun h => absurd h hs, fun _ up => by
      cases up
      exacts [hlabel s hs hin, rfl]⟩).1 hs
  · exact (hG _ s hin ⟨fun _ => rfl, fun h => absurd hs h⟩).2 hs

end FloerLinks.Detection
