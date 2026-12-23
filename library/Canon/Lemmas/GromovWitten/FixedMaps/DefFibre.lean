/-
The fibres of the bundle of the deformations that a torus moves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.FixedMaps.DefBundle
import Canon.Lemmas.GromovWitten.FixedMaps.MovingDeformations
import Canon.Lemmas.GromovWitten.FixedMaps.PushDeformations
import Canon.Lemmas.GromovWitten.FixedMaps.Vertices

/-!
# The moving deformations of an assembled map

A torus acts on the domain of an assembled map, and so on the infinitesimal deformations of the
domain.  Those that it moves smooth the nodes at which covers end.  Such a node is smoothed in the
tensor product of the tangent lines at its branches, so the moving deformations form the fibre of
`defBundle`.

## Main definitions

* `GromovWitten.FixedMaps.IsAssembly.coverNode`: the nodes at which covers end.
* `GromovWitten.FixedMaps.IsAssembly.defEquiv`: the moving deformations as a fibre.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.defEquiv_deformationAction`: the action of the torus.
* `GromovWitten.FixedMaps.IsAssembly.defEquiv_map`: the action of isomorphisms.
-/

open Function Set RiemannSurface Canon.Models.RiemannSphereOnePoint StableMappingClass.Moduli
  GromovWitten.TorusKnotBrane StableMappingClass.Recon
open scoped Manifold OnePoint TensorProduct

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The derivative of an injective holomorphic map of curves does not vanish. -/
theorem curveDeriv_ne_zero {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {i : X → Y}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (hinj : Injective i) (x : X) : curveDeriv i x 1 ≠ 0 := by
  have h := deriv_chart_comp_ne_zero (J := i ∘ (chartAt ℂ x).symm) (chartAt ℂ x).open_target
    (mem_chart_target ℂ x)
    (fun w hw => (hi _).comp w (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hw))
    (fun w hw w' hw' h => (chartAt ℂ x).symm.injOn hw hw' (hinj h))
    (e := ⟨chartAt ℂ (i x), chart_mem_atlas ℂ (i x)⟩) (by simp)
  rw [curveDeriv, (hi x).mfderiv]
  simpa [writtenInExtChartAt, extChartAt, fderivWithin_univ, fderiv_eq_smul_deriv] using h

/-- The derivative of a composite of maps of curves. -/
theorem curveDeriv_comp_one {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [TopologicalSpace Z] [ChartedSpace ℂ Z]
    {f : X → Y} {f' : Y → Z} {x : X} (hf' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f' (f x))
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) :
    curveDeriv (f' ∘ f) x 1 = curveDeriv f' (f x) 1 * curveDeriv f x 1 := by
  refine (curveDeriv_comp_at hf' hf 1).trans ?_
  have h := (curveDeriv f' (f x)).map_smul (curveDeriv f x 1) (1 : ℂ)
  rwa [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

/-- Not more covers end at a vertex than are listed there. -/
theorem card_coverEnds_le (v : Fin a ⊕ Fin b) : (coverEnds Γ m v).card ≤ (slots Γ m v).length := by
  classical
  refine (Finset.card_le_card_of_injOn Sum.inl (fun s hs => ?_)
    Sum.inl_injective.injOn).trans (slots Γ m v).toFinset_card_le
  exact List.mem_toFinset.2 (mem_slots.2 (Finset.mem_filter.1 hs).2)

namespace IsAssembly

/-- **The nodes at which covers end**: one at every end that is attached to a curve, and one at
every point where two covers meet.  The other nodes are those of the curves of the vertices. -/
theorem exists_nodes (hA : IsAssembly Γ m C f i j) :
    ∃ κ : CurveEnd Γ m ⊕ DoublePoint Γ m → Fin f.curve.nodes,
      (∀ s, s((f.curve.node (κ (.inl s))).1, (f.curve.node (κ (.inl s))).2) =
        s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2))) ∧
      (∀ v : DoublePoint Γ m, ∃ s t, s ≠ t ∧ coverEnds Γ m v = {s, t} ∧
        s((f.curve.node (κ (.inr v))).1, (f.curve.node (κ (.inr v))).2) =
          s(j s.1 (endPoint s.2), j t.1 (endPoint t.2))) ∧
      ∀ l, (∃ x, κ x = l) ∨ ∃ v, ¬ IsPoint Γ m v ∧
        (f.curve.node l).1 ∈ range (i v) ∧ (f.curve.node l).2 ∈ range (i v) := by
  have h1 (s : CurveEnd Γ m) : ∃ k, s((f.curve.node k).1, (f.curve.node k).2) =
      s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2)) :=
    (hA.mem_nodePairs _).2 (.inr (.inl ⟨_, endMark s, s.1, s.2, getElem?_endMark s, rfl⟩))
  have hv {v : Fin a ⊕ Fin b} {r : Fin e × Bool} (hr : r ∈ coverEnds Γ m v) :
      slotVertex Γ m (.inl r) = v := (Finset.mem_filter.1 hr).2
  have h2 (v : DoublePoint Γ m) : ∃ k, ∃ s t, s ≠ t ∧ coverEnds Γ m v = {s, t} ∧
      s((f.curve.node k).1, (f.curve.node k).2) =
        s(j s.1 (endPoint s.2), j t.1 (endPoint t.2)) := by
    obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 v.2.2
    have hs := hv (v := v) (r := s) (by simp [h])
    have ht := hv (v := v) (r := t) (by simp [h])
    obtain ⟨k, hk⟩ := (hA.mem_nodePairs _).2 (.inr (.inr ⟨s, t, hst, hs.trans ht.symm,
      hs ▸ v.2.1, rfl⟩))
    exact ⟨k, s, t, hst, h, hk⟩
  choose κ₁ hκ₁ using h1
  choose κ₂ hκ₂ using h2
  refine ⟨Sum.elim κ₁ κ₂, hκ₁, hκ₂, fun l => ?_⟩
  have hl : s((f.curve.node l).1, (f.curve.node l).2) ∈ f.curve.nodePairs := ⟨l, rfl⟩
  rcases (hA.mem_nodePairs _).1 hl with ⟨v, hv, w, -, hw⟩ | ⟨v, x, s, hv, hx, hs⟩ |
    ⟨s, t, hst, hv, hp, hs⟩
  · refine .inr ⟨v, hv, ?_, ?_⟩
    · obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hw ▸ Sym2.mem_mk_left _ _)
      exact ⟨x, hx⟩
    · obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 (hw ▸ Sym2.mem_mk_right _ _)
      exact ⟨x, hx⟩
  · obtain rfl := slotVertex_of_getElem? hx
    exact .inl ⟨.inl ⟨s, hv⟩, eq_of_mem_node (x := j s.1 (endPoint s.2))
      ((hκ₁ ⟨s, hv⟩).symm ▸ Sym2.mem_mk_right _ _) (hs ▸ Sym2.mem_mk_right _ _)⟩
  · have hc : (coverEnds Γ m (slotVertex Γ m (.inl s))).card = 2 := by
      refine le_antisymm ((card_coverEnds_le _).trans ?_) ?_
      · rw [IsPoint] at hp
        omega
      · rw [← Finset.card_pair hst]
        refine Finset.card_le_card fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.1 hr with rfl | hr
        · rfl
        · rw [Finset.mem_singleton.1 hr, hv]
    obtain ⟨s', t', -, h, hk⟩ := hκ₂ ⟨_, hp, hc⟩
    refine .inl ⟨.inr ⟨_, hp, hc⟩, eq_of_mem_node (x := j s.1 (endPoint s.2)) (hk.symm ▸ ?_)
      (hs ▸ Sym2.mem_mk_left _ _)⟩
    have hs' : s ∈ ({s', t'} : Finset (Fin e × Bool)) :=
      h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
    rcases Finset.mem_insert.1 hs' with rfl | h'
    · exact Sym2.mem_mk_left _ _
    · rw [Finset.mem_singleton.1 h']
      exact Sym2.mem_mk_right _ _

variable (hA : IsAssembly Γ m C f i j)

/-- The node at an end of a cover that is attached to a curve, or at a point where covers meet. -/
def coverNode : CurveEnd Γ m ⊕ DoublePoint Γ m → Fin f.curve.nodes :=
  hA.exists_nodes.choose

/-- The branches of the node of a cover and a curve. -/
theorem coverNode_inl (s : CurveEnd Γ m) :
    s((f.curve.node (hA.coverNode (.inl s))).1, (f.curve.node (hA.coverNode (.inl s))).2) =
      s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2)) :=
  hA.exists_nodes.choose_spec.1 s

/-- The branches of the node of two covers. -/
theorem coverNode_inr (v : DoublePoint Γ m) : ∃ s t, s ≠ t ∧ coverEnds Γ m v = {s, t} ∧
    s((f.curve.node (hA.coverNode (.inr v))).1, (f.curve.node (hA.coverNode (.inr v))).2) =
      s(j s.1 (endPoint s.2), j t.1 (endPoint t.2)) :=
  hA.exists_nodes.choose_spec.2.1 v

/-- The other nodes are on the curves of the vertices. -/
theorem exists_coverNode (l : Fin f.curve.nodes) : (∃ x, hA.coverNode x = l) ∨
    ∃ v, ¬ IsPoint Γ m v ∧ (f.curve.node l).1 ∈ range (i v) ∧ (f.curve.node l).2 ∈ range (i v) :=
  hA.exists_nodes.choose_spec.2.2 l

/-- Different ends have different nodes. -/
theorem injective_coverNode : Injective hA.coverNode := by
  have hP {s t : Fin e × Bool} (h : j s.1 (endPoint s.2) = j t.1 (endPoint t.2)) : s = t := by
    obtain ⟨h1, h2⟩ := hA.cover_injective h
    exact Prod.ext h1 (endPoint_injective h2)
  have hv {v : DoublePoint Γ m} {s t : Fin e × Bool} (h : coverEnds Γ m v = {s, t}) :
      slotVertex Γ m (.inl s) = v :=
    (Finset.mem_filter.1 (h ▸ Finset.mem_insert_self s {t} : s ∈ coverEnds Γ m v)).2
  have h12 (s : CurveEnd Γ m) (v : DoublePoint Γ m) :
      hA.coverNode (.inl s) ≠ hA.coverNode (.inr v) := by
    intro h
    obtain ⟨r, t, -, -, h2⟩ := hA.coverNode_inr v
    rw [← h, hA.coverNode_inl s] at h2
    have h3 : i _ ((C _).mark (endMark s)) ∈ s(j r.1 (endPoint r.2), j t.1 (endPoint t.2)) :=
      h2 ▸ Sym2.mem_mk_left _ _
    exact (Sym2.mem_iff.1 h3).elim (hA.curve_ne_cover s.2 _ _ _) (hA.curve_ne_cover s.2 _ _ _)
  rintro (s | v) (t | w) h
  · have h1 := hA.coverNode_inl s
    rw [h, hA.coverNode_inl t] at h1
    have h3 : j t.1.1 (endPoint t.1.2) ∈
        s(i _ ((C _).mark (endMark s)), j s.1.1 (endPoint s.1.2)) := h1 ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.1 h3 with h3 | h3
    · exact absurd h3.symm (hA.curve_ne_cover s.2 _ _ _)
    · exact congrArg _ (Subtype.ext (hP h3.symm))
  · exact absurd h (h12 s w)
  · exact absurd h.symm (h12 t v)
  · obtain ⟨r, t, -, hrt, h1⟩ := hA.coverNode_inr v
    obtain ⟨r', t', -, hrt', h2⟩ := hA.coverNode_inr w
    rw [h, h2] at h1
    have h3 : j r.1 (endPoint r.2) ∈ s(j r'.1 (endPoint r'.2), j t'.1 (endPoint t'.2)) :=
      h1 ▸ Sym2.mem_mk_left _ _
    refine congrArg _ (Subtype.ext ?_)
    rcases Sym2.mem_iff.1 h3 with h3 | h3
    · rw [← hv hrt, hP h3, hv hrt']
    · rw [← hv hrt, hP h3, hv (hrt'.trans (Finset.pair_comm _ _))]

/-- The tangent vector of the curve of a vertex at the end of a cover there.  A deformation smooths
this node by the tensor product of this vector with the tangent vector `1` of the cover. -/
def endVector (s : CurveEnd Γ m) : Deformations f.curve →ₗ[ℂ] ℂ :=
  (curveDeriv (i _) ((C _).mark (endMark s)) 1 * curveDeriv (j s.1.1) (endPoint s.1.2) 1)⁻¹ •
    smoothingCoordinate (hA.coverNode (.inl s))

/-- The coordinate of the tensor product of tangent vectors by which a deformation smooths the node
of two covers. -/
def pointCoordinate (v : DoublePoint Γ m) : Deformations f.curve →ₗ[ℂ] ℂ :=
  (∏ s ∈ coverEnds Γ m v, curveDeriv (j s.1) (endPoint s.2) 1)⁻¹ •
    smoothingCoordinate (hA.coverNode (.inr v))

/-- The **coordinates of the moving deformations** of the domain of an assembled map. -/
def defCoordinates (t : ℂ) : Deformations f.curve →ₗ[ℂ] (defBundle Γ m t).fibre C :=
  LinearMap.pi fun
    | ⟨false, s, _⟩ => hA.endVector s
    | ⟨true, v, _⟩ => LinearMap.pi fun _ : Unit => hA.pointCoordinate v

variable {t : ℂ} {ζ : atlas ℂ f.curve.carrier → ℂ → ℂ}
  (hr : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ)

include hr in
/-- The weight of the torus on the tangent line at an end of a cover. -/
theorem zeroWeight_cover (s : Fin e × Bool) :
    zeroWeight ζ (j s.1 (endPoint s.2)) = endWeight Γ t s := by
  obtain ⟨k, s⟩ := s
  cases s with
  | false =>
    exact (hr.zeroWeight_apply (fieldValue_sphereField_zero ..)).trans
      (zeroWeight_sphereField_zero _)
  | true =>
    exact ((hr.zeroWeight_apply ((fieldValue_sphereField_infty ..).trans neg_zero)).trans
      (zeroWeight_sphereField_infty _)).trans (neg_div _ _).symm

include hA hr

/-- The torus does not move the curves of the vertices. -/
theorem zeroWeight_curve {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) (x : (C v).carrier) :
    zeroWeight ζ (i v x) = 0 := by
  rw [zeroWeight, (hr.eventuallyEq_zero (mem_chart_target ℂ _) fun k hk => ?_).deriv_eq,
    deriv_const]
  rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)] at hk
  obtain ⟨p, hp⟩ := hk
  exact hA.curve_ne_cover hv x k p hp.symm

/-- The torus smooths the nodes of the covers with these weights. -/
theorem zeroWeight_coverNode (x : CurveEnd Γ m ⊕ DoublePoint Γ m) :
    zeroWeight ζ (f.curve.node (hA.coverNode x)).1 +
      zeroWeight ζ (f.curve.node (hA.coverNode x)).2 =
      Sum.elim (fun s : CurveEnd Γ m => endWeight Γ t s.1)
        (fun v : DoublePoint Γ m => ∑ s ∈ coverEnds Γ m v, endWeight Γ t s) x := by
  have h {p q p' q' : f.curve.carrier} (h : s(p, q) = s(p', q')) :
      zeroWeight ζ p + zeroWeight ζ q = zeroWeight ζ p' + zeroWeight ζ q' := by
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, add_comm _ _]
  cases x with
  | inl s =>
    rw [h (hA.coverNode_inl s), hA.zeroWeight_curve hr s.2, zero_add, zeroWeight_cover hr]
    rfl
  | inr v =>
    obtain ⟨s, s', hs, hv, hn⟩ := hA.coverNode_inr v
    rw [h hn, zeroWeight_cover hr, zeroWeight_cover hr, Sum.elim_inr, hv, Finset.sum_pair hs]

/-- The other nodes are not moved. -/
theorem zeroWeight_of_ne_coverNode {l : Fin f.curve.nodes} (hl : ∀ x, hA.coverNode x ≠ l) :
    zeroWeight ζ (f.curve.node l).1 + zeroWeight ζ (f.curve.node l).2 = 0 := by
  obtain ⟨x, hx⟩ | ⟨v, hv, ⟨x, hx⟩, y, hy⟩ := hA.exists_coverNode l
  · exact absurd hx (hl x)
  · rw [← hx, ← hy, hA.zeroWeight_curve hr hv, hA.zeroWeight_curve hr hv, add_zero]

/-- **The torus acts on the coordinates by their weights.** -/
theorem defCoordinates_deformationAction (x : Deformations f.curve) :
    hA.defCoordinates t (deformationAction ⟨ζ, hr.mem⟩ x) =
      (defBundle Γ m t).torusAction C (hA.defCoordinates t x) := by
  have h (y : CurveEnd Γ m ⊕ DoublePoint Γ m) :
      smoothingCoordinate (hA.coverNode y) (deformationAction ⟨ζ, hr.mem⟩ x) =
        Sum.elim (fun s : CurveEnd Γ m => endWeight Γ t s.1)
          (fun v : DoublePoint Γ m => ∑ s ∈ coverEnds Γ m v, endWeight Γ t s) y *
            smoothingCoordinate (hA.coverNode y) x := by
    rw [← hA.zeroWeight_coverNode hr]
    exact map_smul (LinearMap.mul' ℂ ℂ) _ (x.2 (hA.coverNode y))
  funext y
  obtain ⟨b, y⟩ := y
  cases b with
  | false =>
    obtain ⟨s, -⟩ := y
    exact (congrArg (_ * ·) (h (.inl s))).trans (mul_left_comm _ _ _)
  | true =>
    obtain ⟨v, -⟩ := y
    exact funext fun _ => (congrArg (_ * ·) (h (.inr v))).trans (mul_left_comm _ _ _)

omit hA hr in
/-- The torus moves the nodes at which covers end. -/
theorem weight_ne_zero (ht : t ≠ 0) (x : CurveEnd Γ m ⊕ DoublePoint Γ m) :
    Sum.elim (fun s : CurveEnd Γ m => endWeight Γ t s.1)
      (fun v : DoublePoint Γ m => ∑ s ∈ coverEnds Γ m v, endWeight Γ t s) x ≠ 0 := by
  have hd (k : Fin e) : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  have hc (b : Bool) : (if b then -t else t) ≠ 0 := by cases b <;> simpa
  rcases x with s | v
  · exact div_ne_zero (hc _) (hd _)
  · obtain ⟨s, s', hss', hv⟩ := Finset.card_eq_two.1 v.2.2
    have h (r : Fin e × Bool) (hr : r ∈ coverEnds Γ m v) : r.2 = v.1.isRight := by
      rw [← (Finset.mem_filter.1 hr).2, isRight_slotVertex]
    change ∑ s ∈ coverEnds Γ m v, endWeight Γ t s ≠ 0
    rw [hv, Finset.sum_pair hss', endWeight, endWeight, h s (by simp [hv]), h s' (by simp [hv]),
      div_add_div _ _ (hd _) (hd _), mul_comm _ (if v.1.isRight then -t else t), ← mul_add]
    refine div_ne_zero (mul_ne_zero (hc _) ?_) (mul_ne_zero (hd _) (hd _))
    exact_mod_cast (Nat.add_pos_left (Γ.degree_pos s'.1) _).ne'

/-- **The coordinates determine a moving deformation and are arbitrary.** -/
theorem bijective_defCoordinates (ht : t ≠ 0) :
    Bijective ((hA.defCoordinates t).domRestrict
      (LinearMap.range (deformationAction ⟨ζ, hr.mem⟩))) := by
  have hmul : Injective (LinearMap.mul' ℂ ℂ) := by
    rw [show LinearMap.mul' ℂ ℂ = (TensorProduct.lid ℂ ℂ).toLinearMap from
      TensorProduct.ext' fun _ _ => rfl]
    exact (TensorProduct.lid ℂ ℂ).injective
  have h1 (s : CurveEnd Γ m) : (curveDeriv (i _) ((C _).mark (endMark s)) 1 *
      curveDeriv (j s.1.1) (endPoint s.1.2) 1)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero
      (curveDeriv_ne_zero (hA.curve _ s.2).1 (hA.curve _ s.2).2.1.injective _)
      (curveDeriv_ne_zero (hA.cover _).1 (hA.cover _).2.1.injective _))
  have h2 (v : DoublePoint Γ m) :
      (∏ s ∈ coverEnds Γ m v, curveDeriv (j s.1) (endPoint s.2) 1)⁻¹ ≠ 0 :=
    inv_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ =>
      curveDeriv_ne_zero (hA.cover _).1 (hA.cover _).2.1.injective _)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    obtain ⟨h3, h4⟩ := hr.mem_range_deformationAction.1 x.2
    refine Prod.ext h3 (funext fun l => ?_)
    by_cases hl : ∃ y, hA.coverNode y = l
    · obtain ⟨y | y, rfl⟩ := hl
      · exact hmul (((mul_eq_zero.1 (congrFun hx ⟨false, y, ()⟩)).resolve_left (h1 y)).trans
          (map_zero _).symm)
      · exact hmul (((mul_eq_zero.1 (congrFun (congrFun hx ⟨true, y, ()⟩) ())).resolve_left
          (h2 y)).trans (map_zero _).symm)
    · exact h4 l (hA.zeroWeight_of_ne_coverNode hr (not_exists.1 hl))
  · intro b
    let c : CurveEnd Γ m ⊕ DoublePoint Γ m → ℂ := Sum.elim
      (fun s => (curveDeriv (i _) ((C _).mark (endMark s)) 1 *
        curveDeriv (j s.1.1) (endPoint s.1.2) 1)⁻¹⁻¹ * (show ℂ from b ⟨false, s, ()⟩))
      fun v => (∏ s ∈ coverEnds Γ m v, curveDeriv (j s.1) (endPoint s.2) 1)⁻¹⁻¹ * b ⟨true, v, ()⟩ ()
    let x : Deformations f.curve := (0, fun l => extend hA.coverNode c 0 l • (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
    have hx (y) : smoothingCoordinate (hA.coverNode y) x = c y := by
      change LinearMap.mul' ℂ ℂ
        (extend hA.coverNode c 0 (hA.coverNode y) • (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = _
      rw [hA.injective_coverNode.extend_apply, map_smul, LinearMap.mul'_apply, mul_one, smul_eq_mul,
        mul_one]
    refine ⟨⟨x, hr.mem_range_deformationAction.2 ⟨rfl, fun l hl => ?_⟩⟩, ?_⟩
    · change extend hA.coverNode c 0 l • (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) = 0
      rw [extend_apply' _ _ _ fun ⟨y, hy⟩ => weight_ne_zero ht y (by
        rw [← hA.zeroWeight_coverNode hr, hy, hl]), Pi.zero_apply, zero_smul]
    · funext y
      obtain ⟨s, y⟩ := y
      cases s with
      | false =>
        obtain ⟨y, -⟩ := y
        exact (congrArg (_ * ·) (hx (.inl y))).trans (mul_inv_cancel_left₀ (h1 y) _)
      | true =>
        obtain ⟨y, -⟩ := y
        exact funext fun _ =>
          (congrArg (_ * ·) (hx (.inr y))).trans (mul_inv_cancel_left₀ (h2 y) _)

/-- **The deformations of the domain that the torus moves**, as the fibre of `defBundle`. -/
def defEquiv (ht : t ≠ 0) :
    LinearMap.range (deformationAction ⟨ζ, hr.mem⟩) ≃ₗ[ℂ] (defBundle Γ m t).fibre C :=
  .ofBijective _ (hA.bijective_defCoordinates hr ht)

/-- The torus acts on the moving deformations as on the fibre. -/
theorem defEquiv_deformationAction (ht : t ≠ 0)
    (x : LinearMap.range (deformationAction ⟨ζ, hr.mem⟩)) :
    hA.defEquiv hr ht ⟨deformationAction ⟨ζ, hr.mem⟩ x, LinearMap.mem_range_self _ _⟩ =
      (defBundle Γ m t).torusAction C (hA.defEquiv hr ht x) :=
  hA.defCoordinates_deformationAction hr x

omit hA hr in
/-- **Isomorphisms of assembled maps** act on the moving deformations as on the fibres of
`defBundle`. -/
theorem defEquiv_map {C' : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
    {f' : StableMap g (h + n) d} {i' : ∀ v, (C' v).carrier → f'.curve.carrier}
    {j' : Fin e → OnePoint ℂ → f'.curve.carrier} {ζ' : atlas ℂ f'.curve.carrier → ℂ → ℂ}
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j') (ht : t ≠ 0)
    (hζ : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ)
    (hζ' : IsRotation f'.curve.specialSet j' (fun k => t / (Γ.degree k : ℕ)) ζ')
    {H : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier} (hH : f.IsIso f' H)
    {φ : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier}
    (hφ : ∀ v, IsNodalIso (C v) (C' v) (φ v))
    (hi : ∀ v, ¬ IsPoint Γ m v → ∀ x, H.toEquiv (i v x) = i' v ((φ v).toEquiv x))
    (hj : ∀ k z, H.toEquiv (j k z) = j' k z)
    {x : LinearMap.range (deformationAction ⟨ζ, hζ.mem⟩)}
    {x' : LinearMap.range (deformationAction ⟨ζ', hζ'.mem⟩)}
    (hx : x'.1 = hH.pushDeformations x.1) :
    hA'.defEquiv hζ' ht x' = (defBundle Γ m t).map φ hφ (hA.defEquiv hζ ht x) := by
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H.toEquiv := H.mdifferentiable_toFun
  have hj' (s : Fin e × Bool) : curveDeriv (j' s.1) (endPoint s.2) 1 =
      curveDeriv H.toEquiv (j s.1 (endPoint s.2)) 1 * curveDeriv (j s.1) (endPoint s.2) 1 := by
    rw [← funext (hj s.1)]
    exact curveDeriv_comp_one (hd _) ((hA.cover _).1 _)
  have hi' {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) (z : (C v).carrier) :
      curveDeriv (i' v) ((φ v).toEquiv z) 1 * curveDeriv (φ v).toEquiv z 1 =
        curveDeriv H.toEquiv (i v z) 1 * curveDeriv (i v) z 1 := by
    have hφ' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (φ v).toEquiv := (φ v).mdifferentiable_toFun
    rw [← curveDeriv_comp_one ((hA'.curve v hv).1 _) (hφ' _),
      ← curveDeriv_comp_one (hd _) ((hA.curve v hv).1 _)]
    exact congrArg (curveDeriv · z 1) (funext (hi v hv)).symm
  have h0 (s : Fin e × Bool) : curveDeriv (j' s.1) (endPoint s.2) 1 ≠ 0 :=
    curveDeriv_ne_zero (hA'.cover _).1 (hA'.cover _).2.1.injective _
  have hk {k k'} {p q : f.curve.carrier} (h : s((f.curve.node k).1, (f.curve.node k).2) = s(p, q))
      (h' : s((f'.curve.node k').1, (f'.curve.node k').2) = s(H.toEquiv p, H.toEquiv q)) :
      smoothingCoordinate k' x'.1 =
        curveDeriv H.toEquiv p 1 * curveDeriv H.toEquiv q 1 * smoothingCoordinate k x.1 := by
    rw [hx, hH.smoothingCoordinate_pushDeformations _ (k := k)
      (by rw [MapsNode, h, h', Sym2.map_mk])]
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [rfl, congrArg (· * _) (mul_comm _ _)]
  funext y
  obtain ⟨s, y⟩ := y
  cases s with
  | false =>
    obtain ⟨y, -⟩ := y
    have h := hk (hA.coverNode_inl y) (k' := hA'.coverNode (.inl y)) (by
      rw [hA'.coverNode_inl y, hi _ y.2, hj, (hφ _).2])
    have h1 := hi' y.2 ((C _).mark (endMark y))
    rw [← (hφ _).2] at h1
    have h2 := curveDeriv_ne_zero (hA.curve _ y.2).1 (hA.curve _ y.2).2.1.injective
      ((C _).mark (endMark y))
    have h3 := curveDeriv_ne_zero (hA'.curve _ y.2).1 (hA'.curve _ y.2).2.1.injective
      ((C' _).mark (endMark y))
    have h4 := h0 y.1
    rw [hj'] at h4
    have h5 := (curveDeriv (φ _).toEquiv ((C _).mark (endMark y))).map_smul
      ((curveDeriv (i _) ((C _).mark (endMark y)) 1 *
          curveDeriv (j y.1.1) (endPoint y.1.2) 1)⁻¹ *
            smoothingCoordinate (hA.coverNode (.inl y)) x.1) (1 : ℂ)
    rw [smul_eq_mul, mul_one] at h5
    refine Eq.trans ?_ h5.symm
    change (curveDeriv (i' _) ((C' _).mark (endMark y)) 1 *
        curveDeriv (j' y.1.1) (endPoint y.1.2) 1)⁻¹ * smoothingCoordinate _ x'.1 = _
    rw [h, hj', smul_eq_mul]
    have h6 := left_ne_zero_of_mul h4
    have h7 := right_ne_zero_of_mul h4
    field_simp
    linear_combination -smoothingCoordinate (hA.coverNode (.inl y)) x.1 * h1
  | true =>
    obtain ⟨y, -⟩ := y
    obtain ⟨s, s', hs, hv, hn⟩ := hA.coverNode_inr y
    obtain ⟨r, r', hr, hv', hn'⟩ := hA'.coverNode_inr y
    have h := hk hn (k' := hA'.coverNode (.inr y)) (by
      rw [hn', hj, hj]
      have hp : ({r, r'} : Set (Fin e × Bool)) = {s, s'} := by
        rw [← Finset.coe_pair, ← hv', hv, Finset.coe_pair]
      rcases Set.pair_eq_pair_iff.1 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [rfl, Sym2.eq_swap])
    refine funext fun _ => ?_
    change (∏ s ∈ coverEnds Γ m y, curveDeriv (j' s.1) (endPoint s.2) 1)⁻¹ *
        smoothingCoordinate _ x'.1 =
      (∏ s ∈ coverEnds Γ m y, curveDeriv (j s.1) (endPoint s.2) 1)⁻¹ * smoothingCoordinate _ x.1
    have h1 := h0 s
    have h2 := h0 s'
    rw [h, hv, Finset.prod_pair hs, Finset.prod_pair hs]
    rw [hj'] at h1 h2 ⊢
    rw [hj']
    have h3 := left_ne_zero_of_mul h1
    have h4 := right_ne_zero_of_mul h1
    have h5 := left_ne_zero_of_mul h2
    have h6 := right_ne_zero_of_mul h2
    field_simp

end IsAssembly

end GromovWitten.FixedMaps
