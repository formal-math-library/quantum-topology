/-
The deformations of the domain of a fixed stable map that the torus fixes.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluedDeformations
import Canon.Lemmas.GromovWitten.FixedMaps.SectionBundle
import Canon.Lemmas.GromovWitten.FixedMaps.TorusRepresentations

/-!
# The part of weight zero of the deformations

A torus acts on the domain of a stable map that it fixes, and so on the infinitesimal deformations
of the domain.  Those that it fixes are the deformations of the curves at the vertices of the graph
of the map.  So they are the tangent vectors of the space of the fixed maps with this graph.

## Main definition

* `GromovWitten.FixedMaps.IsAssembly.fixedEquiv`: the deformations of the curves at the vertices are
  those that the torus fixes.

## Main result

* `GromovWitten.FixedMaps.AssembledMap.Iso.fixedEquiv_map`: isomorphisms of maps respect this.
-/

open Filter Function Set Topology StableMappingClass.Moduli StableMappingClass.Recon RiemannSurface
  GromovWitten.TorusKnotBrane
open scoped Manifold TensorProduct

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] StableMap.nonempty_carrier

instance {g n : ℕ} (C : StableNodalCurve g n) : Nonempty (toNodalCurve C).carrier :=
  nonempty_carrier C

/-- A part of a part is a part. -/
theorem IsPart.comp {n n' n'' : ℕ} {C : NodalCurve n} {C' : NodalCurve n'} {C'' : NodalCurve n''}
    {i : C.carrier → C'.carrier} {i' : C'.carrier → C''.carrier} (hi' : IsPart C' C'' i')
    (hi : IsPart C C' i) : IsPart C C'' (i' ∘ i) where
  mdifferentiable := hi'.mdifferentiable.comp hi.mdifferentiable
  isOpenEmbedding := hi'.isOpenEmbedding.comp hi.isOpenEmbedding
  mem_specialSet_iff x := (hi'.mem_specialSet_iff _).trans (hi.mem_specialSet_iff x)
  exists_mapsNode k := by
    obtain ⟨k', hk⟩ := hi.exists_mapsNode k
    obtain ⟨k'', hk'⟩ := hi'.exists_mapsNode k'
    exact ⟨k'', by rw [MapsNode, ← hk', ← hk, Sym2.map_map]⟩

/-- **The image of a deformation under a composite.** -/
theorem IsPart.pushDeformations_comp {n n' n'' : ℕ} {C : NodalCurve n} {C' : NodalCurve n'}
    {C'' : NodalCurve n''} [Nonempty C.carrier] [Nonempty C'.carrier] {i : C.carrier → C'.carrier}
    {i' : C'.carrier → C''.carrier} {l : C.carrier → C''.carrier} (hi : IsPart C C' i)
    (hi' : IsPart C' C'' i') (hl : IsPart C C'' l) (h : ∀ x, i' (i x) = l x) (x : Deformations C) :
    hi'.pushDeformations (hi.pushDeformations x) = hl.pushDeformations x := by
  refine Prod.ext (LinearMap.ext fun q => congrArg x.1 (Subtype.ext ?_)) (funext fun k'' => ?_)
  · exact tensorMap_comp hi'.mdifferentiable hi'.isOpenEmbedding hi.mdifferentiable
      hi.isOpenEmbedding hl.isOpenEmbedding h (isTensorAt_of_mem_quadraticDifferentials q.2)
  · obtain rfl : i' ∘ i = l := funext h
    have h1 {k : Fin C.nodes} {k' : Fin C'.nodes} (hk : MapsNode i k k') :
        MapsNode i' k' k'' ↔ MapsNode (i' ∘ i) k k'' := by
      rw [MapsNode, MapsNode, ← hk, Sym2.map_map]
    by_cases hk : ∃ k, MapsNode (i' ∘ i) k k''
    · obtain ⟨k, hk⟩ := hk
      obtain ⟨k', hk'⟩ := hi.exists_mapsNode k
      rw [← sub_eq_zero]
      refine smoothingCoordinate_eq_zero
        (x := hi'.pushDeformations (hi.pushDeformations x) - hl.pushDeformations x).1 ?_
      rw [map_sub, hl.smoothingCoordinate_pushDeformations x hk,
        hi'.smoothingCoordinate_pushDeformations _ ((h1 hk').2 hk),
        hi.smoothingCoordinate_pushDeformations x hk',
        curveDeriv_comp_one (hi'.mdifferentiable _) (hi.mdifferentiable _),
        curveDeriv_comp_one (hi'.mdifferentiable _) (hi.mdifferentiable _)]
      rcases Sym2.eq_iff.1 hk' with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> ring
    · rw [hl.pushDeformations_snd_eq_zero x (not_exists.1 hk)]
      by_cases hk' : ∃ k', MapsNode i' k' k''
      · obtain ⟨k', hk'⟩ := hk'
        refine smoothingCoordinate_eq_zero.1
          ((hi'.smoothingCoordinate_pushDeformations _ hk').trans (mul_eq_zero_of_right _ ?_))
        exact smoothingCoordinate_eq_zero.2 (hi.pushDeformations_snd_eq_zero x fun k h2 =>
          hk ⟨k, (h1 h2).1 hk'⟩)
      · exact hi'.pushDeformations_snd_eq_zero _ (not_exists.1 hk')

/-- The deformations that the torus fixes do not smooth the nodes that it moves. -/
theorem IsRotation.mem_ker_deformationAction {n : ℕ} {C : NodalCurve n}
    {ι : Type*} [Finite ι] {j : ι → OnePoint ℂ → C.carrier} {u : ι → ℂ}
    {ξ : atlas ℂ C.carrier → ℂ → ℂ} (h : IsRotation C.specialSet j u ξ) {x : Deformations C} :
    x ∈ LinearMap.ker (deformationAction ⟨ξ, h.mem⟩) ↔
      ∀ k, zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2 ≠ 0 → x.2 k = 0 := by
  rw [LinearMap.mem_ker, Prod.ext_iff, funext_iff, and_iff_right]
  · refine forall_congr' fun k => ?_
    change (zeroWeight ξ (C.node k).1 + zeroWeight ξ (C.node k).2) • x.2 k = 0 ↔ _
    rw [smul_eq_zero, or_iff_not_imp_left]
  · change x.1 ∘ₗ lieQuadratic C.finite_specialSet ⟨ξ, h.mem⟩ = 0
    rw [h.lieQuadratic_eq_zero, LinearMap.comp_zero]

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}

namespace IsAssembly

/-- **The special points on the curve of a vertex** are the special points of this curve. -/
theorem curve_mem_specialSet_iff (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ m v) {x : (C v).carrier} :
    i v x ∈ f.curve.specialSet ↔ x ∈ (toNodalCurve (C v)).specialSet := by
  have h1 : i v x ∈ f.curve.branchSet ↔ x ∈ (toNodalCurve (C v)).branchSet ∨
      x ∈ (C v).mark '' endMarks Γ m v (numPoints Γ m v) := by
    rw [NodalCurve.mem_branchSet_iff_exists_pair, NodalCurve.mem_branchSet_iff_exists_pair,
      ← mem_branches_iff, ← mem_branches_iff]
    exact hA.mem_branches_curve hv
  constructor
  · rintro (h | ⟨y, hy⟩)
    · obtain h | ⟨y, -, hy⟩ := h1.1 h
      exacts [.inl h, .inr ⟨y, hy⟩]
    · by_cases hp : IsPoint Γ m (slotVertex Γ m (.inr y))
      · obtain ⟨t, ht⟩ := hA.exists_slotVertex_eq hp
        exact (hA.curve_ne_cover hv _ _ _
          (hy.symm.trans (hA.mark_cover y t ht.symm (ht ▸ hp)))).elim
      · obtain ⟨k, hk, hky⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
        rw [hA.length_slots _ hp] at hk
        cases hA.curve_injective hv hp (hy.symm.trans (hA.mark_curve _ ⟨k, hk⟩ y hp hky))
        exact .inr ⟨_, rfl⟩
  · rintro (h | ⟨y, rfl⟩)
    · exact .inl (h1.2 (.inl h))
    · have hy : (y : ℕ) < (slots Γ m v).length := by rw [hA.length_slots v hv]; exact y.2
      rcases hs : (slots Γ m v)[(y : ℕ)] with s | z
      · exact .inl (h1.2 (.inr ⟨y, mem_endMarks.2 ⟨s, List.getElem?_eq_some_iff.2 ⟨hy, hs⟩⟩, rfl⟩))
      · exact .inr ⟨z, hA.mark_curve v y z hv (List.getElem?_eq_some_iff.2 ⟨hy, hs⟩)⟩

/-- The curve of a vertex is a part of the domain. -/
theorem isPart (hA : IsAssembly Γ m C f i j) (v : CurveVertex Γ m) :
    IsPart (toNodalCurve (C v.1)) f.curve (i v.1) where
  mdifferentiable := (hA.curve v.1 v.2).1
  isOpenEmbedding := (hA.curve v.1 v.2).2.1
  mem_specialSet_iff _ := hA.curve_mem_specialSet_iff v.2
  exists_mapsNode k := by
    obtain ⟨k', hk'⟩ := (hA.mem_nodePairs _).2 (.inl ⟨v.1, v.2, _, ⟨k, rfl⟩, rfl⟩)
    exact ⟨k', hk'.symm⟩

variable (hA : IsAssembly Γ m C f i j) {t : ℂ} {ζ : atlas ℂ f.curve.carrier → ℂ → ℂ}
  (hr : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ)
include hA hr

/-- **The torus fixes the nodes of the curves at the vertices**, and moves the other nodes. -/
theorem zeroWeight_eq_zero_iff (ht : t ≠ 0) {l : Fin f.curve.nodes} :
    zeroWeight ζ (f.curve.node l).1 + zeroWeight ζ (f.curve.node l).2 = 0 ↔
      ∃ (v : CurveVertex Γ m) (k : Fin (toNodalCurve (C v.1)).nodes),
        MapsNode (C' := f.curve) (i v.1) k l := by
  constructor
  · intro hl
    obtain ⟨x, rfl⟩ | ⟨v, hv, hx⟩ := hA.exists_coverNode l
    · exact absurd ((hA.zeroWeight_coverNode hr x).symm.trans hl) (weight_ne_zero ht x)
    · have hc (s : Fin e × Bool) :
          j s.1 (endPoint s.2) ∉ s((f.curve.node l).1, (f.curve.node l).2) := by
        intro h
        obtain ⟨x, hx⟩ | ⟨x, hx⟩ := (Sym2.mem_iff.1 h).imp (· ▸ hx.1) (· ▸ hx.2) <;>
        exact hA.curve_ne_cover hv x _ _ hx
      have hl : s((f.curve.node l).1, (f.curve.node l).2) ∈ f.curve.nodePairs := ⟨l, rfl⟩
      obtain ⟨w, hw, _, ⟨k, rfl⟩, hk⟩ | ⟨w, y, s, -, -, hs⟩ | ⟨s, s', -, -, -, hs⟩ :=
        (hA.mem_nodePairs _).1 hl
      exacts [⟨⟨w, hw⟩, k, hk⟩, absurd (hs ▸ Sym2.mem_mk_right _ _) (hc s),
        absurd (hs ▸ Sym2.mem_mk_left _ _) (hc s)]
  · rintro ⟨v, k, hk⟩
    rcases Sym2.eq_iff.1 hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [← h1, ← h2, hA.zeroWeight_curve hr v.2, hA.zeroWeight_curve hr v.2, add_zero]

/-- The quadratic differentials of the domain vanish off the curves of the vertices. -/
theorem quadraticDifferential_eq_zero {q : atlas ℂ f.curve.carrier → ℂ → ℂ}
    (hq : q ∈ quadraticDifferentials f.curve.specialSet) (E : atlas ℂ f.curve.carrier) (z : ℂ)
    (hz : ∀ v : CurveVertex Γ m, E.1.symm z ∉ range (i v.1)) : q E z = 0 := by
  obtain ⟨⟨v, x⟩ | ⟨k, x⟩, hx⟩ := hA.bijective.2 (E.1.symm z)
  · exact absurd ⟨x, hx⟩ (hz v)
  · exact quadraticDifferential_cover (hr.mdifferentiable k) (hr.isOpenEmbedding k)
      f.curve.finite_specialSet.isClosed (hr.preimage_subset k) hq ⟨x, hx⟩

/-- **The deformations of the domain that the torus fixes** are those of the curves at the
vertices. -/
def fixedEquiv (ht : t ≠ 0) : (∀ v : CurveVertex Γ m, Deformations (toNodalCurve (C v.1))) ≃ₗ[ℂ]
    LinearMap.ker (deformationAction ⟨ζ, hr.mem⟩) :=
  have hd (v w : CurveVertex Γ m) (x : (C v.1).carrier) (y : (C w.1).carrier)
      (h : i v.1 x = i w.1 y) : v = w :=
    Subtype.ext (congrArg Sigma.fst (hA.curve_injective v.2 w.2 h))
  have hq := fun q hq => hA.quadraticDifferential_eq_zero hr (q := q) hq
  .trans (.ofInjective (IsPart.gluedDeformations hA.isPart)
    (IsPart.injective_gluedDeformations hA.isPart hd hq)) (.ofEq _ _ (Submodule.ext fun y => by
      rw [IsPart.mem_range_gluedDeformations hA.isPart hd hq, hr.mem_ker_deformationAction]
      refine forall_congr' fun k => imp_congr_left ?_
      rw [Ne, hA.zeroWeight_eq_zero_iff hr ht]
      simp only [not_exists]))

end IsAssembly

/-- **Isomorphisms of assembled maps** act on the deformations that the torus fixes as on those of
the curves at the vertices. -/
theorem AssembledMap.Iso.fixedEquiv_map {A A' : AssembledMap Γ m} (I : A.Iso A') {t : ℂ}
    (ht : t ≠ 0) (x : ∀ v : CurveVertex Γ m, Deformations (toNodalCurve (A.part v.1))) :
    (A'.isAssembly.fixedEquiv (A'.isRotation t) ht fun v => (IsPart.of_biholomorph
      (C := toNodalCurve (A.part v.1)) (C' := toNodalCurve (A'.part v.1)) (I.isNodalIso v.1).1
        fun k => ((I.isNodalIso v.1).2 k).symm).pushDeformations (x v)).1 =
      I.isIso.pushDeformations (A.isAssembly.fixedEquiv (A.isRotation t) ht x).1 := by
  have h1 := IsPart.gluedDeformations_apply A.isAssembly.isPart x
  refine (IsPart.gluedDeformations_apply A'.isAssembly.isPart _).trans (Eq.trans
    (Finset.sum_congr rfl fun v _ => ?_)
      ((congrArg I.isIso.pushDeformations h1).trans (map_sum _ _ _)).symm)
  have h := I.isIso.isPart.comp (A.isAssembly.isPart v)
  have h2 := IsPart.pushDeformations_comp (A.isAssembly.isPart v) I.isIso.isPart h (fun x => rfl)
    (x v)
  exact (IsPart.pushDeformations_comp _ (A'.isAssembly.isPart v) h
    (fun x => (I.domain_curve v.1 v.2 x).symm) (x v)).trans h2.symm

end GromovWitten.FixedMaps
