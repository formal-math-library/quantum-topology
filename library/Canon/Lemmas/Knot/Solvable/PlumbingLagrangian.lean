/-
The Lagrangians with duals of the plumbing of a torus and a sphere.
-/
import Canon.Lemmas.Knot.Solvable.DualLagrangians
import Canon.Lemmas.Knot.Solvable.LagrangianPieces
import Canon.Lemmas.Knot.Solvable.LagrangianSurfaces
import Canon.Lemmas.Knot.Solvable.TorusClasses
import Canon.Lemmas.TopManifold.PlumbingBoundary
import Canon.Lemmas.TopManifold.PlumbingSolution
import Canon.Lemmas.TopManifold.PlumbingSpin

/-!
# The plumbing of a torus and a sphere

The plumbing of the trivial disc bundles over the torus and the sphere has the fundamental group of
the torus.  The sphere lifts to all its coverings and generates a Lagrangian.  Its dual is the
torus, which does not lift to the universal covering.

## Main results

* `TopManifold.Plumbing.isH1Bordism`: the plumbing is an `H₁`-bordism.
* `TopManifold.Plumbing.hasLagrangianWithDuals`: an `(a)`-Lagrangian with `(0)`-duals.
* `TopManifold.Plumbing.not_hasLagrangianWithDuals`: none with `(1)`-duals.
-/

open AlgebraicTopology CategoryTheory Supplements Set SingularHomology Topology

noncomputable section

namespace TopManifold.Plumbing

/-- The plumbing of a torus and a sphere is an `H₁`-bordism. -/
theorem isH1Bordism : IsH1Bordism boundaryMap :=
  ⟨isSpinFourManifold, connectedSpace, .subtypeVal, range_boundaryMap,
    bijective_integralH1_boundary⟩

/-- The sphere and the torus are a Lagrangian with its duals. -/
theorem hasLagrangianWithDuals (a : ℕ) : HasLagrangianWithDuals a 0 isH1Bordism := by
  obtain ⟨b, -, hr, -⟩ := exists_basis
  obtain ⟨o⟩ := nonempty_orientation
  have := connectedSpace
  have := Module.Free.of_basis b
  refine (hasDualClasses_of_surfaces isTopologicalManifold o a.zero_le
    (S := Sum.elim (fun _ => range sphereSlice) fun _ => range torusSlice) b
    (fun _ => isFramedDerivedSurface_sphereSlice a) (fun _ => isFramedDerivedSurface_torusSlice)
    (fun j => ?_) ⟨fun _ => meetOnceTransversely_slices, ?_⟩).hasLagrangianWithDuals a.zero_le
      isH1Bordism
  · rw [Subsingleton.elim j 0]
    exact hr
  · rintro (s | s) (t | t) h h' <;> simp [Subsingleton.elim s t] at h h'

/-- The points `(exp(iτ), 1)` of the torus have a positive height for `0 ≤ τ ≤ 1`. -/
theorem torusHeight_exp_pos {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    0 < torusHeight (Circle.exp τ, 1) := by
  refine lt_min ?_ (by simp)
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩

/-- The spheres over these points. -/
def sphereAt : C(unitInterval × Sphere, plumbing) :=
  ⟨fun x => ⟨((Circle.exp x.1, 1), x.2),
    le_max_of_le_left (torusHeight_exp_pos x.1.2.1 x.1.2.2).le⟩, by fun_prop⟩

/-- **The classes that die in the torus** have the intersection number zero. -/
theorem isIntersectionNumber_zero (o : Orientation (2 + 2) plumbing) {x y : integralH2 plumbing}
    (hx : integralH2Map torusProj x = 0) (hy : integralH2Map torusProj y = 0) :
    MixedLemmas.IsIntersectionNumber o x y 0 := by
  have key : ∀ {z}, integralH2Map torusProj z = 0 → ∃ w, integralH2Map sphereSlice w = z := by
    intro z hz
    obtain ⟨u, w, rfl⟩ := exists_slices_eq z
    have hu : integralH2Map torusProj (integralH2Map torusSlice u) = u := by
      rw [← SphereProduct.map_comp_apply]
      exact SphereProduct.map_id_apply u
    rw [map_add, hu, (map_proj_slice_eq_zero u w).2, add_zero] at hz
    exact ⟨w, by rw [hz, map_zero, zero_add]⟩
  have hint {x : plumbing} (h : 0 < height x.1) : x ∈ manifoldInterior (2 + 2) plumbing :=
    fun hx => h.ne' (boundary_eq.le hx)
  obtain ⟨u, rfl⟩ := key hx
  obtain ⟨v, rfl⟩ := key hy
  let s : C(Sphere, plumbing) := sphereAt.comp (.prodMk (.const _ 1) (.id _))
  have hs : sphereSlice.Homotopic s := ⟨⟨sphereAt, fun y => Subtype.ext (by
    simp [sphereAt, sphereSlice, corner]), fun y => rfl⟩⟩
  have hv : integralH2Map sphereSlice = integralH2Map s := congrArg ModuleCat.Hom.hom
    (singularHomologyFunctor_map_eq_of_homotopic (f := TopCat.ofHom sphereSlice)
      (g := TopCat.ofHom s) _ 2 hs)
  rw [show integralH2Map sphereSlice v = integralH2Map s v from LinearMap.congr_fun hv v]
  refine isIntersectionNumber_zero_of_isClosed isTopologicalManifold o
    (isCompact_range s.continuous).isClosed
    (fun y => hint (lt_max_of_lt_left (zero_lt_one.trans_eq torusHeight_corner.symm)))
    (fun y => hint (lt_max_of_lt_left (torusHeight_exp_pos zero_le_one le_rfl)))
    (fun y y' h => ?_) u v
  have h1 : (1 : Circle) = Circle.exp 1 := congrArg (fun z : plumbing => z.1.1.1) h
  have h2 := congrArg (fun z : Circle => (z : ℂ).re) h1
  simp only [Circle.coe_one, Complex.one_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h2
  linarith [Real.cos_one_le]

/-- **The torus does not lift**: there is no Lagrangian with `(1)`-duals. -/
theorem not_hasLagrangianWithDuals {a b : ℕ} (hb : 1 ≤ b) :
    ¬ HasLagrangianWithDuals a b isH1Bordism := by
  intro h
  obtain ⟨E', E, _, _, r, q, e, o', o, k, l, d, -, hld, hk⟩ :=
    hasDualClasses_of_hasLagrangianWithDuals h
  obtain ⟨B, -⟩ := exists_basis
  rcases k with _ | k
  · rw [rank_eq_card_basis B] at hk
    simp at hk
  obtain ⟨hn, hs, _, ⟨oW, ho⟩, hN, -⟩ := hld 0 0
  have hE : IsTopologicalManifold (2 + 2) E :=
    MixedLemmas.HalfSolvable.isTopologicalManifold_of_isCoveringMap isTopologicalManifold
      hn.isCoveringMap
  have := hE.locallyPathConnectedSpace
  have hq := FurtherNotions.Wall.integralH2Map_torus_eq_zero hb hN torusProj
  have h1 := FurtherNotions.Wall.isIntersectionNumber_push_finsum hE isTopologicalManifold hn hs ho
    fun τ => (hld 0 0).deck τ
  have h0 := isIntersectionNumber_zero oW (hq (integralH2Map r (l 0))) (hq (d 0))
  have h2 := h1.eq isTopologicalManifold two_pos h0
  rw [finsum_eq_single _ 1 fun τ hτ => if_neg fun h => hτ h.2] at h2
  simp at h2

end TopManifold.Plumbing
