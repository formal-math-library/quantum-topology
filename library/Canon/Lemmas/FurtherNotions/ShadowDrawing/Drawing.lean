/-
Surgery on the drawing of a fundamental shadow link.
-/
import Canon.Lemmas.Checks.ShadowLink.DiagramSpace
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Coordinates
import Canon.Lemmas.FurtherNotions.ShadowDrawing.EndSigns
import Canon.Lemmas.FurtherNotions.ShadowDrawing.TreeBall
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Surgery on the drawing of a fundamental shadow link

A connected 4-valent graph in the 3-sphere is thickened to truncated tetrahedra and tubes, with
three strands in each tube.  Surgery on circles around the tubes off a maximal tree gives the
fundamental shadow link.

## Main results

* `FurtherNotions.ShadowDrawing.exists_graph`: the tubes in coordinates that fit to the tetrahedra.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

/-- A triangle is a disc, with its sides on the circle. -/
private theorem exists_disc : ∃ θ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1,
    ∀ x, ‖(θ x : ℂ)‖ = 1 ↔ ∃ i, x.1 i = 0 := by
  let T : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}
  have hmem : ∀ z, z ∈ T ↔ 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1 := fun _ => Iff.rfl
  have hT : IsClosed T := (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hint : ∀ z : ℂ, 0 < z.re → 0 < z.im → z.re + z.im < 1 → z ∈ interior T := by
    intro z h1 h2 h3
    have ho : IsOpen {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
    exact interior_maximal (fun w hw => (hmem w).2 ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩) ho ⟨h1, h2, h3⟩
  have hint' : ∀ z ∈ interior T, 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1 := by
    intro z hz
    let f : ℝ → ℂ := fun t => z + t • (z - (⟨1 / 3, 1 / 3⟩ : ℂ))
    have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hf0 : f 0 = z := by simp [f]
    have hre : ∀ t, (f t).re = z.re + t * (z.re - 1 / 3) := fun t => by simp [f]
    have him : ∀ t, (f t).im = z.im + t * (z.im - 1 / 3) := fun t => by simp [f]
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 (isOpen_interior.preimage hf) 0 (by
      change f 0 ∈ interior T
      rw [hf0]
      exact hz)
    have hδ : 0 < ε / 2 := half_pos hε
    have h' : f (ε / 2) ∈ T := interior_subset (h (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact half_lt_self hε))
    obtain ⟨a1, a2, a3⟩ := (hmem _).1 h'
    rw [hre] at a1 a3
    rw [him] at a2 a3
    generalize ε / 2 = δ at *
    refine ⟨?_, ?_, ?_⟩
    · by_contra hn
      nlinarith [mul_nonneg hδ.le (sub_nonneg.2 (not_lt.1 hn))]
    · by_contra hn
      nlinarith [mul_nonneg hδ.le (sub_nonneg.2 (not_lt.1 hn))]
    · by_contra hn
      nlinarith [mul_nonneg hδ.le (sub_nonneg.2 (not_lt.1 hn))]
  have hconv : Convex ℝ T := by
    intro x hx y hy a b ha hb hab
    obtain ⟨x1, x2, x3⟩ := (hmem x).1 hx
    obtain ⟨y1, y2, y3⟩ := (hmem y).1 hy
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    have him : (a • x + b • y).im = a * x.im + b * y.im := by simp
    rw [hmem, hre, him]
    exact ⟨add_nonneg (mul_nonneg ha x1) (mul_nonneg hb y1),
      add_nonneg (mul_nonneg ha x2) (mul_nonneg hb y2), by
        nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left y3 hb]⟩
  have hbdd : Bornology.IsBounded T :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => by
      obtain ⟨z1, z2, z3⟩ := (hmem z).1 hz
      rw [mem_closedBall_zero_iff]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_nonneg z1, abs_of_nonneg z2]
      exact z3
  obtain ⟨h, -, h1, h2⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    ⟨(⟨1 / 4, 1 / 4⟩ : ℂ), hint _ (by norm_num) (by norm_num) (by norm_num)⟩ hbdd
  rw [hT.closure_eq] at h1
  let p : stdSimplex ℝ (Fin 3) → ℂ := fun x =>
    ((x.1 0 : ℝ) : ℂ) + ((x.1 1 : ℝ) : ℂ) * Complex.I
  have hco : ∀ i, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hpc : Continuous p := (Complex.continuous_ofReal.comp (hco 0)).add
    ((Complex.continuous_ofReal.comp (hco 1)).mul continuous_const)
  have hre : ∀ x, (p x).re = x.1 0 := fun x => by simp [p]
  have him : ∀ x, (p x).im = x.1 1 := fun x => by simp [p]
  have hsum : ∀ x : stdSimplex ℝ (Fin 3), x.1 0 + x.1 1 + x.1 2 = 1 := fun x => by
    have hx : ∑ i, x.1 i = 1 := x.2.2
    rwa [Fin.sum_univ_three] at hx
  have hpT : ∀ x, p x ∈ T := fun x => by
    rw [hmem, hre, him]
    exact ⟨x.2.1 0, x.2.1 1, by linarith [hsum x, x.2.1 2]⟩
  have hcb : ∀ x, h (p x) ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [← h1]
    exact mem_image_of_mem h (hpT x)
  let f : stdSimplex ℝ (Fin 3) → closedBall (0 : ℂ) 1 := fun x => ⟨h (p x), hcb x⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have e' := congrArg Subtype.val hxy
      have e : p x = p y := h.injective e'
      have e0 : x.1 0 = y.1 0 := (hre x).symm.trans ((congrArg Complex.re e).trans (hre y))
      have e1 : x.1 1 = y.1 1 := (him x).symm.trans ((congrArg Complex.im e).trans (him y))
      have e2 : x.1 2 = y.1 2 := by linarith [hsum x, hsum y]
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      · exact e0
      · exact e1
      · exact e2
    · rintro ⟨w, hw⟩
      have hw' := hw
      rw [← h1] at hw'
      obtain ⟨z, hz, hzw⟩ := hw'
      obtain ⟨a1, a2, a3⟩ := (hmem z).1 hz
      have hx : ![z.re, z.im, 1 - z.re - z.im] ∈ stdSimplex ℝ (Fin 3) := by
        refine ⟨fun i => ?_, ?_⟩
        · fin_cases i
          · exact a1
          · exact a2
          · change 0 ≤ 1 - z.re - z.im
            linarith
        · rw [Fin.sum_univ_three]
          change z.re + z.im + (1 - z.re - z.im) = 1
          ring
      have hpz : p ⟨_, hx⟩ = z := Complex.ext (hre _) (him _)
      exact ⟨⟨_, hx⟩, Subtype.ext ((congrArg h hpz).trans hzw)⟩
  have hfc : Continuous (Equiv.ofBijective f hf) := (h.continuous.comp hpc).subtype_mk hcb
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc, fun x => ?_⟩
  change ‖h (p x)‖ = 1 ↔ ∃ i, x.1 i = 0
  rw [← mem_sphere_zero_iff_norm, ← h2, h.injective.mem_set_image, hT.frontier_eq]
  constructor
  · rintro ⟨-, hn⟩
    by_contra hne
    have hpos : ∀ i, 0 < x.1 i := fun i => (x.2.1 i).lt_of_ne fun h => hne ⟨i, h.symm⟩
    exact hn (hint _ (by rw [hre]; exact hpos 0) (by rw [him]; exact hpos 1)
      (by rw [hre, him]; linarith [hsum x, hpos 2]))
  · rintro ⟨i, hi⟩
    refine ⟨hpT x, fun hz => ?_⟩
    obtain ⟨b1, b2, b3⟩ := hint' _ hz
    rw [hre] at b1 b3
    rw [him] at b2 b3
    have hs := hsum x
    fin_cases i
    · exact b1.ne' hi
    · exact b2.ne' hi
    · have hi' : x.1 2 = 0 := hi
      linarith

variable {g : ℕ} {D : FundamentalShadowLink g} {tree : Set (Fin g × Fin 4)}
  {ball : C(Fin g × Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {tube : C(D.ShadowEdge × closedBall (0 : ℂ) 1 × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {braid : D.ShadowEdge → Fin 3 → C(I, closedBall (0 : ℂ) 1)}

/-- **The graph**, with coordinates in the tubes that fit to those of the tetrahedra. -/
theorem exists_graph (hp : ∀ e ∈ tree, D.partner e ∈ tree) (hn : tree.ncard + 2 = 2 * g)
    (hc : ∀ v w,
      Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ tree ∧ (D.partner (x, i)).1 = y) v w)
    (hball : Function.Injective ball) (htube : Function.Injective tube)
    (h0 : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 0} =
      ball '' {x | x.1 = e.1.1 ∧ x.2.1 e.1.2 = 2 / 3})
    (h1 : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 1} =
      ball '' {x | x.1 = (D.partner e.1).1 ∧ x.2.1 (D.partner e.1).2 = 2 / 3})
    (hbt : ∀ e z t x, tube (e, z, t) = ball x → t = 0 ∨ t = 1)
    (hs : ∀ e k t, ‖(braid e k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|) :
    ∃ (G : Checks.ShadowLinkGraph D)
      (Ψ : D.ShadowEdge → C(closedBall (0 : ℂ) 1 × I, closedBall (0 : ℂ) 1))
      (a : D.ShadowEdge → Fin 3 → C(I, closedBall (0 : ℂ) 1)), G.tree = tree ∧ G.ball = ball ∧
        (∀ e t, Function.Bijective fun z => Ψ e (z, t)) ∧
        (∀ e z t, G.tube (e, z, t) = tube (e, Ψ e (z, t), t)) ∧
        (∀ e (w : Circle) (ζ : closedBall (0 : ℂ) 1),
          (Ψ e (TubeSurgery.around w ⟨(ζ : ℂ) / 2, TubeSurgery.half_mem ζ⟩) : ℂ) =
            (3 / 4 + (ζ : ℂ).re / 8 : ℝ) * w) ∧
        ∀ e k t, Ψ e (a e k t, t) = braid e k t ∧ ‖(a e k t : ℂ)‖ ≤ TubeSurgery.waist t := by
  obtain ⟨θ, hθ⟩ := exists_disc
  let b : Fin g → C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun v =>
    ball.comp ⟨fun p => (v, p), by fun_prop⟩
  have hb : ∀ v, Function.Injective (b v) := fun v p q h => congrArg Prod.snd (hball h)
  let c : D.ShadowEdge → C(closedBall (0 : ℂ) 1 × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    fun e => tube.comp ⟨fun x => (e, x), by fun_prop⟩
  have hc' : ∀ e, Function.Injective (c e) := fun e x y h => congrArg Prod.snd (htube h)
  have hend : ∀ (e : D.ShadowEdge) (t : I) (f : Fin g × Fin 4),
      tube '' {x | x.1 = e ∧ x.2.2 = t} = ball '' {x | x.1 = f.1 ∧ x.2.1 f.2 = 2 / 3} →
        c e '' {x | x.2 = t} = b f.1 '' {p | p.1 f.2 = 2 / 3} := by
    intro e t f h
    have h2 : c e '' {x | x.2 = t} = tube '' {x | x.1 = e ∧ x.2.2 = t} := by
      ext s
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(e, x), ⟨rfl, hx⟩, rfl⟩
      · rintro ⟨⟨_, x⟩, ⟨rfl, hx⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [h2, h]
    ext s
    constructor
    · rintro ⟨⟨_, p⟩, ⟨rfl, hp⟩, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(f.1, p), ⟨rfl, hp⟩, rfl⟩
  choose π π' Ψ a h2 h3 h4 h5 h6 h7 h8 using fun e => exists_coordinates (hb e.1.1)
    (hb (D.partner e.1).1) (hc' e) (hend e 0 e.1 (h0 e)) (hend e 1 (D.partner e.1) (h1 e)) (hs e) hθ
  let tube' : C(D.ShadowEdge × closedBall (0 : ℂ) 1 × I,
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun x => tube (x.1, Ψ x.1 x.2, x.2.2), continuous_prod_of_discrete_left.2 fun e => by
      exact tube.continuous.comp (continuous_const.prodMk
        ((Ψ e).continuous.prodMk continuous_snd))⟩
  have htube' : Function.Injective tube' := by
    rintro ⟨e, z, t⟩ ⟨e', z', t'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj (htube h)
    obtain ⟨h, rfl⟩ := Prod.mk.inj h
    rw [(h4 e t).1 h]
  obtain ⟨m, hm⟩ := exists_mirror (Manifold.sphereOrientation 3) hb
    (t := fun e => tube'.comp ⟨fun x => (e, θ x.1, x.2), by fun_prop⟩)
    (fun e x y h => by
      obtain ⟨h9, h10⟩ := Prod.mk.inj (Prod.mk.inj (htube' h)).2
      exact Prod.ext (θ.injective h9) h10) h5 h6 fun e w k x p h => hbt e _ k _ h
  exact ⟨{
    tree := tree
    partner_mem := hp
    ncard_tree := hn
    connected := hc
    ball := ball
    injective_ball := hball
    tube := tube'
    injective_tube := htube'
    disc := θ
    norm_disc_eq_one_iff := hθ
    start := π
    start_zero := h2
    stop := π'
    stop_zero := h3
    tube_zero := h5
    tube_one := h6
    eq_of_tube_eq_ball := fun e z t x h => hbt e _ t x h
    mirror := m
    sign_eq_iff := hm }, Ψ, a, rfl, rfl, h4, fun _ _ _ => rfl, h7, h8⟩

/-- A point at the end of a tube where a strand of a tetrahedron ends is a corner. -/
theorem exists_vertex (G : Checks.ShadowLinkGraph D) {e : D.ShadowEdge} {z : closedBall (0 : ℂ) 1}
    {t : I} (h : G.tube (e, z, t) ∈ G.ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0}) :
    ∃ c, G.disc (stdSimplex.vertex c) = z := by
  obtain ⟨w, rfl⟩ := G.disc.surjective z
  obtain ⟨x, hx, h⟩ := h
  rw [eq_comm, G.tube_eq_ball_iff] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    exact (permBlock_slab_mem_blockEdges_iff.1 hx).imp fun c hc => congrArg G.disc hc

/-- **The surgery diagram.** -/
theorem exists_diagram (hp : ∀ e ∈ tree, D.partner e ∈ tree) (hn : tree.ncard + 2 = 2 * g)
    (hc : ∀ v w,
      Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ tree ∧ (D.partner (x, i)).1 = y) v w)
    (hball : Function.Injective ball) (htube : Function.Injective tube)
    (h0 : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 0} =
      ball '' {x | x.1 = e.1.1 ∧ x.2.1 e.1.2 = 2 / 3})
    (h1 : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 1} =
      ball '' {x | x.1 = (D.partner e.1).1 ∧ x.2.1 (D.partner e.1).2 = 2 / 3})
    (hbt : ∀ e z t x, tube (e, z, t) = ball x → t = 0 ∨ t = 1)
    (hK : TopManifold.IsSubmanifold 3 3 (range ball ∪ tube '' {x | x.1.1 ∈ tree}))
    (hi : ∀ e t, Function.Injective fun k => braid e k t)
    (hs : ∀ e k t, ‖(braid e k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|)
    (hm : ∀ e k t, t = 0 ∨ t = 1 → tube (e, braid e k t, t) ∈
      ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0})
    (hD : ∀ e k x y, tube (e, braid e k 0, 0) = ball x → tube (e, braid e k 1, 1) = ball y →
      ∀ j, y.2.1 (D.gluing e.1 j) = x.2.1 j) :
    ∃ R : Checks.ShadowLinkDiagram D, R.tree = tree ∧
      R.link = ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0} ∪
        {s | ∃ e k t, tube (e, braid e k t, t) = s} ∧
      ∀ (e : {e : D.ShadowEdge // e.1 ∉ R.tree}) (w : Circle) (ζ z : closedBall (0 : ℂ) 1) (t : I),
        (z : ℂ) = (3 / 4 + (ζ : ℂ).re / 8 : ℝ) * w → (t : ℝ) = 1 / 2 + (ζ : ℂ).im / 4 →
          R.meridian (e, w, ζ) = tube (e.1, z, t) := by
  obtain ⟨G, Ψ, a, rfl, rfl, h2, h3, h4, h5⟩ := exists_graph hp hn hc hball htube h0 h1 hbt hs
  have hpart : G.treePart = range G.ball ∪ tube '' {x | x.1.1 ∈ G.tree} := by
    refine congrArg (range G.ball ∪ ·) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨e, z, t⟩, he, rfl⟩
      exact ⟨(e, Ψ e (z, t), t), he, (h3 e z t).symm⟩
    · rintro _ ⟨⟨e, z, t⟩, he, rfl⟩
      obtain ⟨y, rfl⟩ := (h2 e t).2 z
      exact ⟨(e, y, t), he, h3 e y t⟩
  obtain ⟨c, hc1, hc2⟩ := exists_bicollar_of_isSubmanifold G (hpart ▸ hK)
  obtain ⟨ρ, hρ1, hρ2, hρ3⟩ := exists_treeReflection G hc1 hc2
  have h6 : ∀ e k t, G.tube (e, a e k t, t) = tube (e, braid e k t, t) := fun e k t =>
    (h3 _ _ _).trans (congrArg (fun z => tube (e, z, t)) (h5 e k t).1)
  have h7 : ∀ e k t, t = 0 ∨ t = 1 → ∃ c, G.disc (stdSimplex.vertex c) = a e k t :=
    fun e k t ht => exists_vertex G (by rw [h6]; exact hm e k t ht)
  have h8 : ∀ e t, Function.Injective fun k => a e k t := fun e t k l h =>
    hi e t ((h5 e k t).1.symm.trans ((congrArg (fun z => Ψ e (z, t)) h).trans (h5 e l t).1))
  -- the strands, named by their first ends
  choose f hf using fun e k => h7 e k 0 (.inl rfl)
  have hf' : ∀ e, Function.Bijective (f e) := fun e => Finite.injective_iff_bijective.1
    fun k l h => h8 e 0 ((hf e k).symm.trans
      ((congrArg (fun c => G.disc (stdSimplex.vertex c)) h).trans (hf e l)))
  let τ : ∀ e : D.ShadowEdge, Equiv.Perm (Fin 3) := fun e => (Equiv.ofBijective (f e) (hf' e)).symm
  have hτ : ∀ e k, f e (τ e k) = k := fun e =>
    (Equiv.ofBijective (f e) (hf' e)).apply_symm_apply
  have hτ' : ∀ e k, τ e (f e k) = k := fun e =>
    (Equiv.ofBijective (f e) (hf' e)).symm_apply_apply
  have h9 : ∀ e k l, D.gluing e.1 (G.start e k.succ) = G.stop e l.succ →
      a e (τ e k) 1 = G.disc (stdSimplex.vertex l) := by
    intro e k l h
    obtain ⟨l', hl'⟩ := h7 e (τ e k) 1 (.inr rfl)
    have h10 := hD e (τ e k) _ _ ((h6 _ _ _).symm.trans
      ((congrArg (fun z => G.tube (e, z, 0)) ((hf _ _).symm.trans (by rw [hτ]))).trans
        (G.tube_zero e (stdSimplex.vertex k)))) ((h6 _ _ _).symm.trans
      ((congrArg (fun z => G.tube (e, z, 1)) hl'.symm).trans (G.tube_one e (stdSimplex.vertex l'))))
      (G.start e k.succ)
    rw [h] at h10
    have h11 := (permBlock_slab_succ _ _ _ _).symm.trans (h10.trans (permBlock_slab_succ _ _ _ _))
    have h12 : (Pi.single l' 1 : Fin 3 → ℝ) l = (Pi.single k 1 : Fin 3 → ℝ) k :=
      mul_left_cancel₀ (by norm_num) h11
    rw [Pi.single_eq_same, Pi.single_apply] at h12
    rw [← hl', show l = l' by by_contra h; rw [if_neg h] at h12; exact zero_ne_one h12]
  refine ⟨{
    toShadowLinkGraph := G
    reflection := ρ
    reflection_reflection := hρ1
    mem_or_reflection_mem := hρ2
    reflection_eq_iff := hρ3
    braid := fun e k => a e (τ e k)
    injective_braid := fun e t => (h8 e t).comp (τ e).injective
    norm_braid_le := fun e k t => (h5 e _ t).2
    braid_zero := fun e k => (hf _ _).symm.trans (by rw [hτ])
    braid_one := h9 }, rfl, congrArg₂ (· ∪ ·) rfl (Set.ext fun s => ⟨?_, ?_⟩),
    fun e w ζ z t hz ht => ?_⟩
  · rintro ⟨e, k, t, rfl⟩
    exact ⟨e, τ e k, t, (h6 _ _ _).symm⟩
  · rintro ⟨e, k, t, rfl⟩
    exact ⟨e, f e k, t, (congrArg (fun k => G.tube (e, a e k t, t)) (hτ' e k)).trans (h6 _ _ _)⟩
  · refine (h3 e.1 _ _).trans (congrArg (fun x => tube (e.1, x)) (Prod.ext (Subtype.ext ?_)
      (Subtype.ext ?_)))
    · exact (h4 e.1 w ζ).trans hz.symm
    · rw [ht]
      change TubeSurgery.place _ = _
      rw [TubeSurgery.place, Complex.div_ofNat_im]
      ring

/-- **Surgery on the drawing gives the fundamental shadow link.** -/
theorem exists_homeomorph_surgery [T2Space D.Space] (hp : ∀ e ∈ tree, D.partner e ∈ tree)
    (hn : tree.ncard + 2 = 2 * g)
    (hc : ∀ v w,
      Relation.ReflTransGen (fun x y => ∃ i, (x, i) ∈ tree ∧ (D.partner (x, i)).1 = y) v w)
    (hball : Function.Injective ball) (htube : Function.Injective tube)
    (h0 : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 0} =
      ball '' {x | x.1 = e.1.1 ∧ x.2.1 e.1.2 = 2 / 3})
    (h1 : ∀ e, tube '' {x | x.1 = e ∧ x.2.2 = 1} =
      ball '' {x | x.1 = (D.partner e.1).1 ∧ x.2.1 (D.partner e.1).2 = 2 / 3})
    (hbt : ∀ e z t x, tube (e, z, t) = ball x → t = 0 ∨ t = 1)
    (hK : TopManifold.IsSubmanifold 3 3 (range ball ∪ tube '' {x | x.1.1 ∈ tree}))
    (hi : ∀ e t, Function.Injective fun k => braid e k t)
    (hs : ∀ e k t, ‖(braid e k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|)
    (hm : ∀ e k t, t = 0 ∨ t = 1 → tube (e, braid e k t, t) ∈
      ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0})
    (hD : ∀ e k x y, tube (e, braid e k 0, 0) = ball x → tube (e, braid e k 1, 1) = ball y →
      ∀ j, y.2.1 (D.gluing e.1 j) = x.2.1 j)
    {circle : C({e : D.ShadowEdge // e.1 ∉ tree} × Circle × closedBall (0 : ℂ) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hcircle : Function.Injective circle)
    (h : ∀ e (w : Circle) (ζ : closedBall (0 : ℂ) 1), ∃ (z : closedBall (0 : ℂ) 1) (t : I),
      (z : ℂ) = (3 / 4 + (ζ : ℂ).re / 8 : ℝ) * w ∧ (t : ℝ) = 1 / 2 + (ζ : ℂ).im / 4 ∧
        circle (e, w, ζ) = tube (e.1, z, t)) :
    ∃ F : DehnFilling (LinkTubularNeighborhood.surgeryGluing circle hcircle fun _ => 1) ≃ₜ D.Space,
      F '' (DehnFilling.ofSpace _ '' {x | x.1 ∈
        ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0} ∪
          {s | ∃ e k t, tube (e, braid e k t, t) = s}}) = D.link := by
  obtain ⟨R, rfl, h2, h3⟩ := exists_diagram hp hn hc hball htube h0 h1 hbt hK hi hs hm hD
  obtain rfl : circle = R.meridian := by
    ext1 ⟨e, w, ζ⟩
    obtain ⟨z, t, hz, ht, h4⟩ := h e w ζ
    exact h4.trans (h3 e w ζ z t hz ht).symm
  rw [← h2]
  exact R.exists_homeomorph

end FurtherNotions.ShadowDrawing
