/-
The number of automorphisms of a stable map that is glued along a graph.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Shape
import Canon.Lemmas.GromovWitten.VirtualClass.ChartGroup
import Canon.Lemmas.GromovWitten.VirtualClass.VertexStabilizer

/-!
# The automorphisms of a map glued along a graph

An automorphism of a stable map that is glued along a graph consists of a symmetry of the graph,
with roots of unity at the edges, and of isomorphisms of the polar maps at the vertices.  So the
order of the group of automorphisms is a product.

## Main results

* `GromovWitten.IsGraphGlued.card_automorphisms`
* `GromovWitten.FixedMaps.IsChartMap.card_automorphisms`
-/

open Function Set OnePoint Manifold StableMappingClass.Moduli StableMappingClass.Recon
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane GromovWitten.FixedMaps
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

section

variable {n n' : ℕ} {μ : Fin n → ℕ} {μ' : Fin n' → ℕ} {P : PolarMap μ} {P' : PolarMap μ'} {R : ℝ}
  {D : Fin n → ℂ → P.curve.carrier} {D' : Fin n' → ℂ → P'.curve.carrier} {σ : Fin n ≃ Fin n'}
  {ζ : Fin n → ℂ} {c c' : RiemannSurface.Biholomorph P.curve.carrier P'.curve.carrier}

/-- An automorphism that keeps the roots, followed by an isomorphism, turns them as this does. -/
theorem IsRootIso.comp {i : RiemannSurface.Biholomorph P.curve.carrier P.curve.carrier}
    (hi : IsRootIso P P R D D (.refl _) 1 i) (h : IsRootIso P P' R D D' σ ζ c) :
    IsRootIso P P' R D D' σ ζ (biholTrans i c) := by
  refine ⟨⟨?_, fun x => (h.isMapIso.2 _).trans (hi.isMapIso.2 x)⟩, fun k u hu => ?_⟩
  · rw [← h.isMapIso.1]
    conv_rhs => rw [← hi.isMapIso.1, image_image]
    refine image_congr fun z _ => ?_
    rw [Sym2.map_map]
    rfl
  · have h1 := hi.apply_root k u hu
    rw [Pi.one_apply, one_mul, Equiv.refl_apply] at h1
    exact (congrArg c.toEquiv h1).trans (h.apply_root k u hu)

/-- Two isomorphisms that turn the roots alike differ by an automorphism that keeps the roots. -/
theorem IsRootIso.comp_symm (h : IsRootIso P P' R D D' σ ζ c) (h' : IsRootIso P P' R D D' σ ζ c') :
    IsRootIso P P R D D (.refl _) 1 (biholTrans c' (biholSymm c)) := by
  refine ⟨⟨?_, fun x => ?_⟩, fun k u hu => ?_⟩
  · refine (Sym2.map.injective c.toEquiv.injective).image_injective ?_
    rw [h.isMapIso.1, ← h'.isMapIso.1, image_image]
    refine image_congr fun z _ => (Sym2.map_map z).trans (Sym2.map_congr fun x _ => ?_)
    exact c.toEquiv.apply_symm_apply _
  · have h1 := h.isMapIso.2 (c.toEquiv.symm (c'.toEquiv x))
    rw [c.toEquiv.apply_symm_apply, h'.isMapIso.2] at h1
    exact h1.symm
  · rw [Pi.one_apply, one_mul, Equiv.refl_apply]
    exact c.toEquiv.symm_apply_eq.2 ((h'.apply_root k u hu).trans (h.apply_root k u hu).symm)

end

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {f : StableMap g 0 d}
  {P : ∀ v, PolarMap fun i : Fin (slots Γ ![] v).length => placeDegree Γ v i} {R : ℝ}
  (hR : 1 < R) {D : ∀ v, Fin (slots Γ ![] v).length → ℂ → (P v).curve.carrier}
  (hD : ∀ v, (P v).IsRoots R (D v)) {j : ∀ v, (P v).curve.carrier → f.curve.carrier}
  (h : IsGraphGlued Γ f P R D j)

include hR h in
/-- The polar maps at the vertices cover a map that is glued from them. -/
theorem IsGraphGlued.exists_apply_eq (y : f.curve.carrier) :
    ∃ v x, (P v).toFun x ∈ sphereDisc R ∧ j v x = y := by
  rcases mem_sphereDisc_or hR (f.toFun y) with hy | hy
  · obtain ⟨⟨v, x⟩, hx, rfl⟩ := h.bijOn_left.surjOn hy
    exact ⟨.inl v, x, hx, rfl⟩
  · obtain ⟨⟨v, x⟩, hx, rfl⟩ := h.bijOn_right.surjOn hy
    exact ⟨.inr v, x, hx, rfl⟩

include h in
/-- The parts of the polar maps on one side are embedded. -/
theorem IsGraphGlued.eq_of_apply_eq {v w : Fin a ⊕ Fin b} (hvw : v.isRight = w.isRight)
    {x : (P v).curve.carrier} (hx : (P v).toFun x ∈ sphereDisc R) {y : (P w).curve.carrier}
    (hy : (P w).toFun y ∈ sphereDisc R) (hxy : j v x = j w y) :
    (⟨v, x⟩ : Σ v, (P v).curve.carrier) = ⟨w, y⟩ := by
  rcases v with v | v <;> rcases w with w | w
  · have h1 := h.bijOn_left.injOn (x₁ := ⟨v, x⟩) (x₂ := ⟨w, y⟩) hx hy hxy
    cases h1
    rfl
  · cases hvw
  · cases hvw
  · have h1 := h.bijOn_right.injOn (x₁ := ⟨v, x⟩) (x₂ := ⟨w, y⟩) hx hy hxy
    cases h1
    rfl

include hD in
/-- The roots of the polar maps at the vertices have no points in common. -/
theorem eq_of_root_eq {v w : Fin a ⊕ Fin b} {k : Fin (slots Γ ![] v).length}
    {l : Fin (slots Γ ![] w).length} {u u' : ℂ} (hu : u ∈ rootDisc (placeDegree Γ v k) R)
    (hu' : u' ∈ rootDisc (placeDegree Γ w l) R)
    (h : (⟨v, D v k u⟩ : Σ v, (P v).curve.carrier) = ⟨w, D w l u'⟩) :
    (⟨v, k⟩ : Σ v, Fin (slots Γ ![] v).length) = ⟨w, l⟩ ∧ u = u' := by
  obtain rfl : v = w := congrArg Sigma.fst h
  have h1 : D v k u = D v l u' := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  obtain rfl : k = l := by
    by_contra hkl
    exact disjoint_left.1 ((hD v).disjoint hkl) ⟨u, hu, h1⟩ ⟨u', hu', rfl⟩
  exact ⟨rfl, (hD v).injOn k hu hu' h1⟩

include hR in
/-- A polar map has a point whose value is not near `∞`. -/
theorem PolarMap.IsRoots.exists_mem {n : ℕ} {μ : Fin n → ℕ} {P : PolarMap μ}
    {D : Fin n → ℂ → P.curve.carrier} (hD : P.IsRoots R D) (x : P.curve.carrier) :
    ∃ y, P.toFun y ∈ sphereDisc R := by
  rcases mem_sphereDisc_or hR (P.toFun x) with hx | hx
  · exact ⟨x, hx⟩
  · obtain ⟨i, -⟩ := hD.exists_apply_eq x hx
    exact ⟨D i 1, (hD.toFun_mem_iff hR (one_mem_rootRing hR).1).2 (one_mem_rootRing hR)⟩

include hR hD h in
/-- An automorphism of a map that is glued along a graph **determines the symmetry** of the graph
and the roots of unity at the edges. -/
theorem IsGraphGlued.eq_of_isRootIso (hP : ∀ v, (P v).IsStable (Γ.genus v))
    {ρ ρ' : Renumbering a b e} {hρ : IsRenumbering ρ Γ ![] Γ ![]}
    {hρ' : IsRenumbering ρ' Γ ![] Γ ![]} {ζ ζ' : Fin e → ℂ}
    (hζ : ∀ k, ζ k ^ (Γ.degree k : ℕ) = 1) (hζ' : ∀ k, ζ' k ^ (Γ.degree k : ℕ) = 1)
    {i : ∀ v, RiemannSurface.Biholomorph (P v).curve.carrier (P (ρ.vertex v)).curve.carrier}
    {i' : ∀ v, RiemannSurface.Biholomorph (P v).curve.carrier (P (ρ'.vertex v)).curve.carrier}
    (hi : ∀ v, IsRootIso (P v) (P (ρ.vertex v)) R (D v) (D (ρ.vertex v)) (hρ.place v)
      (placeRoot Γ ζ v) (i v))
    (hi' : ∀ v, IsRootIso (P v) (P (ρ'.vertex v)) R (D v) (D (ρ'.vertex v)) (hρ'.place v)
      (placeRoot Γ ζ' v) (i' v))
    (hj : ∀ v x, (P v).toFun x ∈ sphereDisc R →
      j (ρ.vertex v) ((i v).toEquiv x) = j (ρ'.vertex v) ((i' v).toEquiv x)) :
    (ρ, ζ) = (ρ', ζ') := by
  have h1 (v) (x) (hx : (P v).toFun x ∈ sphereDisc R) :
      (⟨ρ.vertex v, (i v).toEquiv x⟩ : Σ v, (P v).curve.carrier) =
        ⟨ρ'.vertex v, (i' v).toEquiv x⟩ :=
    h.eq_of_apply_eq (by rw [Renumbering.isRight_vertex, Renumbering.isRight_vertex])
      (by rwa [(hi v).isMapIso.2]) (by rwa [(hi' v).isMapIso.2]) (hj v x hx)
  have h2 (v) : ρ.vertex v = ρ'.vertex v := by
    obtain ⟨q⟩ := (hP v).connected.toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep q
    obtain ⟨y, hy⟩ := (hD v).exists_mem hR x
    exact congrArg Sigma.fst (h1 v y hy)
  have h3 (k) : ρ.2.2 k = ρ'.2.2 k ∧ ζ k = ζ' k := by
    obtain ⟨⟨v, x⟩, rfl⟩ := (leftSlots Γ).surjective k
    have h0 := one_mem_rootRing (m := placeDegree Γ (.inl v) x) hR
    have h4 := h1 (.inl v) _ (((hD _).toFun_mem_iff hR h0.1).2 h0)
    rw [(hi _).apply_root x 1 h0.1, (hi' _).apply_root x 1 h0.1, mul_one, mul_one] at h4
    obtain ⟨h5, h6⟩ := eq_of_root_eq hD (by
      rw [hρ.placeDegree_place, ← mul_one (placeRoot Γ ζ _ x)]
      exact (mul_mem_rootDisc (placeRoot_pow hζ _ x)).2 h0.1) (by
      rw [hρ'.placeDegree_place, ← mul_one (placeRoot Γ ζ' _ x)]
      exact (mul_mem_rootDisc (placeRoot_pow hζ' _ x)).2 h0.1) h4
    have h7 := congrArg (fun p => slotEdge Γ p.1 p.2) h5
    simp only [slotEdge_place] at h7
    exact ⟨h7, h6⟩
  refine Prod.ext (Prod.ext (Equiv.ext fun v => ?_) (Prod.ext (Equiv.ext fun v => ?_)
    (Equiv.ext fun k => (h3 k).1))) (funext fun k => (h3 k).2)
  · exact Sum.inl_injective (h2 (.inl v))
  · exact Sum.inr_injective (h2 (.inr v))

include hR hD h in
/-- **The number of automorphisms** of a map that is glued along a graph: the number of the
symmetries of the graph, with roots of unity at the edges, that the polar maps respect, times the
numbers of automorphisms of the polar maps that keep the roots. -/
theorem IsGraphGlued.card_automorphisms (hP : ∀ v, (P v).IsStable (Γ.genus v)) :
    Nat.card f.automorphisms = Nat.card {p : Renumbering a b e × (Fin e → ℂ) //
      ∃ hρ : IsRenumbering p.1 Γ ![] Γ ![], (∀ k, p.2 k ^ (Γ.degree k : ℕ) = 1) ∧ ∀ v, ∃ i,
        IsRootIso (P v) (P (p.1.vertex v)) R (D v) (D (p.1.vertex v)) (hρ.place v)
          (placeRoot Γ p.2 v) i} *
      ∏ v, Nat.card {i // IsRootIso (P v) (P v) R (D v) (D v) (.refl _) 1 i} := by
  rw [← Nat.card_pi, ← Nat.card_prod]
  choose hρ hζ i hi using fun p : {p : Renumbering a b e × (Fin e → ℂ) //
      ∃ hρ : IsRenumbering p.1 Γ ![] Γ ![], (∀ k, p.2 k ^ (Γ.degree k : ℕ) = 1) ∧ ∀ v, ∃ i,
        IsRootIso (P v) (P (p.1.vertex v)) R (D v) (D (p.1.vertex v)) (hρ.place v)
          (placeRoot Γ p.2 v) i} => p.2
  choose c hc hcj using fun p
      (s : ∀ v, {i // IsRootIso (P v) (P v) R (D v) (D v) (.refl _) 1 i}) =>
    h.exists_isMapIso hR hD h (hρ p) (hζ p) fun v => (s v).2.comp (hi p v)
  refine (Nat.card_congr (Equiv.ofBijective (fun q => ⟨(c q.1 q.2).toEquiv, c q.1 q.2,
    ⟨(hc q.1 q.2).1, fun i => i.elim0, (hc q.1 q.2).2⟩, rfl⟩) ⟨?_, ?_⟩)).symm
  · rintro ⟨p, s⟩ ⟨p', s'⟩ hs
    have hj (v) (x) (hx : (P v).toFun x ∈ sphereDisc R) :=
      (hcj p s v x hx).symm.trans ((DFunLike.congr_fun (congrArg Subtype.val hs) (j v x)).trans
        (hcj p' s' v x hx))
    obtain rfl : p = p' := Subtype.ext (h.eq_of_isRootIso hR hD hP (hζ p) (hζ p')
      (fun v => (s v).2.comp (hi p v)) (fun v => (s' v).2.comp (hi p' v)) hj)
    refine Prod.ext rfl (funext fun v => Subtype.ext (biholomorph_toEquiv_injective
      (Equiv.ext fun x => ?_)))
    rcases mem_sphereDisc_or hR ((P v).toFun x) with hx | hx
    · have h1 := h.eq_of_apply_eq rfl (by rwa [((s v).2.comp (hi p v)).isMapIso.2])
        (by rwa [((s' v).2.comp (hi p v)).isMapIso.2]) (hj v x hx)
      exact (i p v).toEquiv.injective (eq_of_heq (Sigma.mk.inj_iff.1 h1).2)
    · obtain ⟨k, u, hu, rfl⟩ := (hD v).exists_apply_eq x hx
      exact ((s v).2.apply_root k u hu).trans ((s' v).2.apply_root k u hu).symm
  · rintro ⟨_, e, he, rfl⟩
    obtain ⟨ρ, hρ', ζ, hζ', hi'⟩ := h.exists_isRootIso hR hD hD hP hP h ⟨he.1, he.2.2⟩
    choose i' hi' hij using hi'
    refine ⟨(⟨(ρ, ζ), hρ', hζ', fun v => ⟨i' v, hi' v⟩⟩,
      fun v => ⟨_, (hi ⟨(ρ, ζ), hρ', hζ', fun v => ⟨i' v, hi' v⟩⟩ v).comp_symm (hi' v)⟩),
      Subtype.ext (Equiv.ext fun y => ?_)⟩
    obtain ⟨v, x, hx, rfl⟩ := h.exists_apply_eq hR y
    exact (hcj _ _ v x hx).trans ((congrArg (j _) ((i _ v).toEquiv.apply_symm_apply _)).trans
      (hij v x hx))

/-- **The number of automorphisms** of the stable map of a point in the chart of a graph: the number
of the symmetries of the graph that fix the point, times the numbers of automorphisms of the vectors
at the vertices. -/
theorem FixedMaps.IsChartMap.card_automorphisms {hd : 0 < d} {y : GraphChart Γ hd}
    (hy : IsChartMap y f) : Nat.card f.automorphisms =
      Nat.card (MulAction.stabilizer (symmetryGroup Γ) y) * ∏ v, (y.1 v).stabilizerCard := by
  obtain ⟨P, t, R, D, j, hR, hP, hD, ht, h⟩ := hy
  rw [h.card_automorphisms hR hD fun v => (isComplete_graphModel hd).isStable (hP v)]
  obtain rfl : (fun v i => curveDeriv (D v i) 0 1) = t := funext₂ ht
  have hS (s : symmetryGroup Γ) : (∀ k, (((s.1.left (s.1.right.2.2 k) : ℂˣ) : ℂ)⁻¹) ^
      (Γ.degree k : ℕ) = 1) := fun k => by rw [inv_pow, symmetryGroup_pow, inv_one]
  refine congrArg₂ _ (Nat.card_congr (Equiv.ofBijective (fun s => ⟨(s.1.1.right, fun k =>
    ((s.1.1.left (s.1.1.right.2.2 k) : ℂˣ) : ℂ)⁻¹), s.1.2.1, hS s.1,
      (GraphChart.isCarried_inv_iff hR hD hD hP hP s.1.2.1 (hS s.1)).1 (by
        simpa only [inv_inv] using smul_eq_iff.1 s.2)⟩) ⟨fun s s' h => ?_, ?_⟩)).symm
    (Finset.prod_congr rfl fun v _ => ?_)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
    refine Subtype.ext (Subtype.ext (SemidirectProduct.ext (funext fun k => Units.ext ?_) h1))
    have h3 := inv_injective (congrFun h2 (s.1.1.right.2.2.symm k))
    dsimp only at h1 h3
    rwa [← h1, Equiv.apply_symm_apply] at h3
  · rintro ⟨⟨ρ, ζ⟩, hρ, hζ, hc⟩
    obtain ⟨s, rfl, hs⟩ := exists_symmetryGroup_eq hρ (ζ := fun k => (ζ k)⁻¹) fun k => by
      rw [inv_pow, hζ, inv_one]
    refine ⟨⟨s, smul_eq_iff.2 ?_⟩, Subtype.ext (Prod.ext rfl (funext fun k => ?_))⟩
    · rw [hs]
      exact (GraphChart.isCarried_inv_iff hR hD hD hP hP hρ hζ).2 hc
    · exact (congrArg (·⁻¹) (congrFun hs k)).trans (inv_inv _)
  · rw [← hasStabilizers_graphModel Γ hd v _ _ _ (hP v)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    refine (isRootIso_iff (one_pos.trans hR) (hD v) (hD v) (fun _ => rfl)
      fun _ => one_pow _).trans (and_congr Iff.rfl (forall_congr' fun i => ?_))
    rw [one_mul, Equiv.refl_apply]

end GromovWitten
