import Canon.Lemmas.FareySet.LiftedArc
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeClosure
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.FareySet.OppositeOrder
import Canon.Lemmas.QuantumTrace.Bridge.CoveringPart
import Canon.Lemmas.QuantumTrace.FareyHiatt.GeometricLift

/-!
# One Farey set serves all triangulations of a surface

Let a punctured surface have a universal cover with its Farey set, that is, an ideal triangulation
`FareySet.IdealTriangulation` in this cover. Then every ideal triangulation of the surface has a
lift to the same cover, whichever of its two cyclic orders the Farey set has: the faces of a
triangulation of a connected surface all turn in one sense, and the mirror image of the
triangulation has the same edges. The labels of the lift are read off the arcs of the surface: a
pair of cusps carries the index of an edge exactly when a lift of this edge joins the two cusps.

## Main definitions and results

* `Published.Links.Triangulation.exists_isGeometricLift`: the lift of a triangulation.
* `Published.Links.Triangulation.Joins`: a lift of an arc joins two cusps.
* `Published.Links.Triangulation.label_eq_some_iff_joins`: the labels of the lift.
* `Published.Links.Triangulation.exists_isLiftedArc_of_family`: a family of arcs between marked
  points keeps its cusps.
-/

open Filter Topology Set Surface FareySet FareySet.IdealTriangulation
open scoped unitInterval

namespace Published.Links.Triangulation

universe u

variable {K : Type u} [TopologicalSpace K] {P : Set K} {G C X ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → {x : K // x ∉ P}} {cusp : C → Filter X}
  {G' C' X' ι' : Type*} [Group G'] [CircularOrder C'] [MulAction G' C'] [TopologicalSpace X']
  [MulAction G' X'] [SimplyConnectedSpace X'] {p' : X' → {x : K // x ∉ P}} {cusp' : C' → Filter X'}

omit [TopologicalSpace K] in
/-- An arc of the complement of the marked points as a function on the closed interval. -/
theorem exists_extend (f : Ioo (0 : ℝ) 1 → {x : K // x ∉ P}) :
    ∃ γ : I → K, ∀ t, γ (toUnitInterval t) = (f t).1 := by
  have hinj : Function.Injective toUnitInterval := fun s t h =>
    Subtype.ext (congrArg (fun r : I => (r : ℝ)) h)
  exact ⟨Function.extend toUnitInterval (fun t => (f t).1) fun _ => (f ⟨1 / 2, by norm_num⟩).1,
    fun t => hinj.extend_apply _ _ t⟩

/-- Each labelled pair of cusps is the pair of ends of a lift of a chosen side on its edge. -/
theorem exists_lift_of_label (T' : FareySet.IdealTriangulation G' p' cusp' ι') {n : ℕ}
    {lam : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι'}
    {π' : C' × C' × C' → Fin n × Fin 3}
    (hπ' : IsCornerMap G' T'.label lam.side π') (hL' : HasFaceLifts p' cusp' T'.label lam π')
    {f : Fin n} {k : Fin 3} {s : Sym2 C'} (hs : T'.label s = some (lam.side f k)) :
    ∃ (a b : C') (u : Ioo (0 : ℝ) 1 → X'), s = s(a, b) ∧ Continuous u ∧
      (∀ t, p' (u t) = edgeArc lam f k t) ∧ Tendsto u (comap Subtype.val (𝓝 0)) (cusp' a) ∧
      Tendsto u (comap Subtype.val (𝓝 1)) (cusp' b) := by
  obtain ⟨v, x, y, hc, hv⟩ := hπ'.surj (f, k)
  obtain ⟨u, hu, hup, hu0, hu1⟩ := T'.exists_lift_edgeArc hL' hc
  rw [hv] at hup
  have hl : T'.label s(v, x) = some (lam.side f k) := by rw [hπ'.label_eq v x y hc, hv]
  obtain ⟨g, rfl⟩ := T'.exists_smul_eq _ _ _ hl hs
  have := T'.isQuotientCoveringMap.toContinuousConstSMul
  exact ⟨g • v, g • x, fun t => g • u t, rfl, hu.const_smul g,
    fun t => (T'.isQuotientCoveringMap.map_smul _).trans (hup t), T'.tendsto_smul_cusp g hu0,
    T'.tendsto_smul_cusp g hu1⟩

omit [CircularOrder C] [SimplyConnectedSpace X] [CircularOrder C'] [SimplyConnectedSpace X'] in
/-- The cusps of the second cover carried back to the first. -/
theorem tendsto_symm_cusp (Ψ : X ≃ₜ X') (φ : C ≃ C') (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c))
    (c : C') : Tendsto Ψ.symm (cusp' c) (cusp (φ.symm c)) := by
  conv_lhs => rw [← φ.apply_symm_apply c]
  rw [← hφ, tendsto_map'_iff, Ψ.symm_comp_self]
  exact tendsto_id

/-- **The edges of a second lifted triangulation do not cross in the first Farey set.** -/
theorem not_crosses_symm (T : FareySet.IdealTriangulation G p cusp ι)
    (T' : FareySet.IdealTriangulation G' p' cusp' ι') {n : ℕ}
    {lam : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι'}
    {π' : C' × C' × C' → Fin n × Fin 3} (hπ' : IsCornerMap G' T'.label lam.side π')
    (hL' : HasFaceLifts p' cusp' T'.label lam π') (Ψ : X ≃ₜ X') (φ : C ≃ C')
    (hΨ : ∀ z, p' (Ψ z) = p z) (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c)) {s t : Sym2 C'}
    (hs : (T'.label s).isSome) (ht : (T'.label t).isSome) :
    ¬ Crosses (Sym2.map φ.symm s) (Sym2.map φ.symm t) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ht
  -- a lifted side, carried to the first cover
  have key : ∀ {f : Fin n} {k : Fin 3} {γ : I → K} {r : Sym2 C'},
      (∀ t, γ (toUnitInterval t) = (edgeArc lam f k t).1) → T'.label r = some (lam.side f k) →
      ∃ (a b : C) (u : Ioo (0 : ℝ) 1 → X), Sym2.map φ.symm r = s(a, b) ∧
        IsLiftedArc p cusp γ u a b := by
    intro f k γ r hγ hr
    obtain ⟨a, b, u, rfl, hu, hup, hu0, hu1⟩ := exists_lift_of_label T' hπ' hL' hr
    refine ⟨_, _, fun t => Ψ.symm (u t), rfl, Ψ.symm.continuous.comp hu, fun t => ?_,
      (tendsto_symm_cusp Ψ φ hφ a).comp hu0, (tendsto_symm_cusp Ψ φ hφ b).comp hu1⟩
    rw [← hΨ, Ψ.apply_symm_apply, hup, hγ]
  obtain ⟨f, k, rfl⟩ := lam.side_surjective i
  obtain ⟨γ, hγ⟩ := exists_extend (edgeArc lam f k)
  obtain ⟨a, b, u, ha, hu⟩ := key hγ hi
  rw [ha]
  have hinj : ∀ s t, γ (toUnitInterval s) = γ (toUnitInterval t) → s = t := fun s t h =>
    (isClosedEmbedding_edgeArc lam f k).injective (Subtype.ext (by rw [← hγ, h, hγ]))
  by_cases hij : j = lam.side f k
  · obtain ⟨c, d, w, hc, hw⟩ := key hγ (hj.trans (congrArg some hij))
    obtain ⟨g, -, rfl, rfl⟩ := T.exists_smul_eq_of_isLiftedArc hu hw
    rw [hc]
    exact T.not_crosses_smul_of_injective hu hinj g
  · obtain ⟨f₂, k₂, rfl⟩ := lam.side_surjective j
    obtain ⟨γ₂, hγ₂⟩ := exists_extend (edgeArc lam f₂ k₂)
    obtain ⟨c, d, w, hc, hw⟩ := key hγ₂ hj
    rw [hc]
    have h := T.not_crosses_smul_of_disjoint hu hw (fun s t e => ?_) 1
    · rwa [one_smul, one_smul] at h
    · rw [hγ, hγ₂] at e
      have h₁ : edgeArc lam f₂ k₂ t ∈ lam.edgeSet (lam.side f₂ k₂) :=
        range_edgeArc lam f₂ k₂ ▸ mem_range_self t
      have h₂ : edgeArc lam f k s ∈ lam.edgeSet (lam.side f k) :=
        range_edgeArc lam f k ▸ mem_range_self s
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint hij) h₁ (Subtype.ext e ▸ h₂)

omit [Group G] [MulAction G C] in
/-- Two triangles on one side whose other sides do not cross lie on different sides of it. -/
theorem sbtw_iff_of_not_crosses {a b c d : C} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) (n₁ : ¬ Crosses s(a, c) s(b, d))
    (n₂ : ¬ Crosses s(b, c) s(a, d)) : sbtw a b c ↔ sbtw b a d := by
  rw [crosses_iff] at n₁ n₂
  obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw a
  have hb := (hbot b).lt_of_ne hab
  have hc := (hbot c).lt_of_ne hac
  have hd := (hbot d).lt_of_ne had
  simp only [hL] at *
  clear hL hbot
  rcases hbc.lt_or_gt with h1 | h1 <;> rcases hbd.lt_or_gt with h2 | h2 <;>
    rcases hcd.lt_or_gt with h3 | h3 <;> grind

omit [Group G] [MulAction G C] in
/-- **Adjacent faces turn in one sense.** -/
theorem sbtw_iff_of_adjacent {label : Sym2 C' → Option ι'} {ψ : C' → C}
    (hψ : Function.Injective ψ)
    (hcross : ∀ s t : Sym2 C', (label s).isSome → (label t).isSome →
      ¬ Crosses (Sym2.map ψ s) (Sym2.map ψ t)) {v x y z : C'} (h : IsCorner label v x y)
    (h' : IsCorner label x v z) : sbtw (ψ v) (ψ x) (ψ y) ↔ sbtw (ψ x) (ψ v) (ψ z) := by
  have hyz : y ≠ z := by
    rintro rfl
    exact sbtw_asymm h.1 h'.1.cyclic_right
  have e₁ : (label s(v, y)).isSome := Sym2.eq_swap (a := y) (b := v) ▸ h.2.2.2
  have e₂ : (label s(x, z)).isSome := Sym2.eq_swap (a := z) (b := x) ▸ h'.2.2.2
  exact sbtw_iff_of_not_crosses (hψ.ne h.ne_fst_snd) (hψ.ne h.ne_fst_thd)
    (hψ.ne h.ne_snd_thd) (hψ.ne h'.ne_snd_thd) (hψ.ne h'.ne_fst_thd) (hψ.ne hyz)
    (hcross _ _ e₁ e₂) (hcross _ _ h.2.2.1 h'.2.2.1)

/-- **All faces turn in one sense.** The corners of a second lifted triangulation of a connected
surface are all counterclockwise, or all clockwise, for the cyclic order of the first Farey
set. -/
theorem sbtw_symm_or [ConnectedSpace {x : K // x ∉ P}]
    (T : FareySet.IdealTriangulation G p cusp ι)
    (T' : FareySet.IdealTriangulation G' p' cusp' ι') {n : ℕ}
    {lam : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι'}
    {π' : C' × C' × C' → Fin n × Fin 3} (hπ' : IsCornerMap G' T'.label lam.side π')
    (hL' : HasFaceLifts p' cusp' T'.label lam π') (Ψ : X ≃ₜ X') (ρ : G ≃* G') (φ : C ≃ C')
    (hΨ : ∀ z, p' (Ψ z) = p z) (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c))
    (hφρ : ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c) :
    (∀ v x y, IsCorner T'.label v x y → sbtw (φ.symm v) (φ.symm x) (φ.symm y)) ∨
      ∀ v x y, IsCorner T'.label v x y → sbtw (φ.symm y) (φ.symm x) (φ.symm v) := by
  have := T.isFareyAction
  have := T'.isFareyAction
  have hφρ' : ∀ (g : G') (c : C'), φ.symm (g • c) = ρ.symm g • φ.symm c := fun g c =>
    φ.injective (by rw [hφρ, φ.apply_symm_apply, φ.apply_symm_apply, ρ.apply_symm_apply])
  have hcross : ∀ s t : Sym2 C', (T'.label s).isSome → (T'.label t).isSome →
      ¬ Crosses (Sym2.map φ.symm s) (Sym2.map φ.symm t) := fun s t =>
    not_crosses_symm T T' hπ' hL' Ψ φ hΨ hφ
  have rot : ∀ {v x y : C'}, IsCorner T'.label v x y → IsCorner T'.label x y v :=
    fun h => ⟨h.1.cyclic_left, h.2.2.1, h.2.2.2, h.2.1⟩
  -- corners of one face
  have same : ∀ {v x y v' x' y' : C'}, IsCorner T'.label v x y → IsCorner T'.label v' x' y' →
      (π' (v, x, y)).1 = (π' (v', x', y')).1 →
      (sbtw (φ.symm v) (φ.symm x) (φ.symm y) ↔ sbtw (φ.symm v') (φ.symm x') (φ.symm y')) := by
    intro v x y v' x' y' h h' e
    have aux : ∀ {v' x' y' : C'}, IsCorner T'.label v' x' y' → π' (v, x, y) = π' (v', x', y') →
        (sbtw (φ.symm v) (φ.symm x) (φ.symm y) ↔
          sbtw (φ.symm v') (φ.symm x') (φ.symm y')) := by
      intro v' x' y' h' e
      obtain ⟨g, hg⟩ := (hπ'.eq_iff _ _ _ _ _ _ h h').1 e
      obtain ⟨rfl, hg⟩ := Prod.ext_iff.1 hg
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hg
      simp only [Prod.smul_fst, Prod.smul_snd, hφρ', sbtw_smul_iff]
    have h1 := hπ'.rotate _ _ _ h'
    have h2 := hπ'.rotate _ _ _ (rot h')
    rw [h1] at h2
    rcases (show ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 1 + 1 by decide) (π' (v, x, y)).2
      (π' (v', x', y')).2 with hk | hk | hk
    · exact aux h' (Prod.ext e hk)
    · exact (aux (rot h') (by rw [h1]; exact Prod.ext e hk)).trans
        ⟨SBtw.sbtw.cyclic_right, SBtw.sbtw.cyclic_left⟩
    · exact (aux (rot (rot h')) (by rw [h2]; exact Prod.ext e hk)).trans
        ⟨SBtw.sbtw.cyclic_left, SBtw.sbtw.cyclic_right⟩
  -- corners of linked faces
  have link : ∀ {v x y v' x' y' : C'}, IsCorner T'.label v x y → IsCorner T'.label v' x' y' →
      FaceLinked lam.side (π' (v, x, y)).1 (π' (v', x', y')).1 →
      (sbtw (φ.symm v) (φ.symm x) (φ.symm y) ↔ sbtw (φ.symm v') (φ.symm x') (φ.symm y')) := by
    rintro v x y v' x' y' h h' ⟨k, l, hkl⟩
    obtain ⟨a, b, c, hc, hπc⟩ := hπ'.surj ((π' (v, x, y)).1, k)
    obtain ⟨a', b', c', hc', hπc'⟩ := hπ'.surj ((π' (v', x', y')).1, l)
    rw [same h hc (by rw [hπc]), same h' hc' (by rw [hπc'])]
    have e₁ := hπ'.label_eq _ _ _ hc
    have e₂ := hπ'.label_eq _ _ _ hc'
    rw [hπc] at e₁
    rw [hπc', ← hkl] at e₂
    obtain ⟨g, hg⟩ := T'.exists_smul_eq _ _ _ e₂ e₁
    have hcg : IsCorner T'.label (g • a') (g • b') (g • c') := isCorner_smul T'.label_smul g hc'
    have hπg : π' (a', b', c') = π' (g • a', g • b', g • c') :=
      (hπ'.eq_iff _ _ _ _ _ _ hc' hcg).2 ⟨g, rfl⟩
    rw [same hc' hcg (by rw [← hπg])]
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hcg ⊢
      rw [IsCorner.unique T'.not_crosses hcg hc]
    · rw [h1, h2] at hcg ⊢
      exact sbtw_iff_of_adjacent φ.symm.injective hcross hc hcg
  obtain ⟨v₀, x₀, y₀, h₀⟩ := T'.isLabelling.exists_isCorner
  have all : ∀ f, Relation.ReflTransGen (FaceLinked lam.side) (π' (v₀, x₀, y₀)).1 f →
      ∀ v x y, IsCorner T'.label v x y → (π' (v, x, y)).1 = f →
      (sbtw (φ.symm v) (φ.symm x) (φ.symm y) ↔ sbtw (φ.symm v₀) (φ.symm x₀) (φ.symm y₀)) := by
    intro f hf
    induction hf with
    | refl => exact fun v x y h e => same h h₀ e
    | tail _ hl ih =>
      rintro v x y h rfl
      rename_i b _
      obtain ⟨a', b', c', hc', hπc'⟩ := hπ'.surj (b, 0)
      have hb : (π' (a', b', c')).1 = b := by rw [hπc']
      exact (link hc' h (by rwa [hb])).symm.trans (ih _ _ _ hc' hb)
  have key : ∀ v x y, IsCorner T'.label v x y →
      (sbtw (φ.symm v) (φ.symm x) (φ.symm y) ↔ sbtw (φ.symm v₀) (φ.symm x₀) (φ.symm y₀)) :=
    fun v x y h => all _ (reflTransGen_faceLinked_of_connectedSpace lam _ _) v x y h rfl
  by_cases hs : sbtw (φ.symm v₀) (φ.symm x₀) (φ.symm y₀)
  · exact .inl fun v x y h => (key v x y h).2 hs
  · refine .inr fun v x y h => ?_
    have hn := mt (key v x y h).1 hs
    have h' := (sbtw_or_sbtw (φ.symm.injective.ne h.ne_fst_snd) (φ.symm.injective.ne h.ne_fst_thd)
      (φ.symm.injective.ne h.ne_snd_thd)).resolve_left hn
    exact h'.cyclic_left

/-- The surface under a triangulation on a Farey set is connected. -/
theorem connectedSpace_of_farey (T : FareySet.IdealTriangulation G p cusp ι) :
    ConnectedSpace {x : K // x ∉ P} :=
  T.isQuotientCoveringMap.surjective.connectedSpace
    T.isQuotientCoveringMap.isCoveringMap.continuous

/-- The universal cover of a triangulated surface is locally path-connected. -/
theorem locallyPathConnectedSpace_cover (T : FareySet.IdealTriangulation G p cusp ι) {F : Type*}
    (lam : Surface.IdealTriangulation {x : K // x ∉ P} F ι') : LocallyPathConnectedSpace X := by
  have : LocallyPathConnectedSpace (IdealRealization lam.side) :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot (SideGlued lam.side)))
  have : LocallyPathConnectedSpace {x : K // x ∉ P} :=
    lam.toHomeomorph.isQuotientMap.locallyPathConnectedSpace
  exact T.isQuotientCoveringMap.isCoveringMap.locallyPathConnectedSpace

/-- A second lifted triangulation whose corners are counterclockwise for the first Farey set is
carried to it. -/
theorem exists_hasFaceLifts_of_sbtw (T : FareySet.IdealTriangulation G p cusp ι)
    (T' : FareySet.IdealTriangulation G' p' cusp' ι') {n : ℕ}
    {lam : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι'}
    {π' : C' × C' × C' → Fin n × Fin 3} (hπ' : IsCornerMap G' T'.label lam.side π')
    (hL' : HasFaceLifts p' cusp' T'.label lam π') (Ψ : X ≃ₜ X') (ρ : G ≃* G') (φ : C ≃ C')
    (hΨ : ∀ z, p' (Ψ z) = p z) (hφ : ∀ c : C, map Ψ (cusp c) = cusp' (φ c))
    (hφρ : ∀ (g : G) (c : C), φ (g • c) = ρ g • φ c)
    (h : ∀ v x y, IsCorner T'.label v x y → sbtw (φ.symm v) (φ.symm x) (φ.symm y)) :
    ∃ (L : FareySet.IdealTriangulation G p cusp ι') (π : C × C × C → Fin n × Fin 3),
      IsCornerMap G L.label lam.side π ∧ HasFaceLifts p cusp L.label lam π := by
  have hord := T'.isLabelling.sbtw_equiv_iff_of_forall_isCorner φ h
  have hl := T'.isLabelling.comp_equiv ρ φ hφρ hord
  have hπ := hπ'.comp_equiv ρ φ hφρ hord
  have hL := HasFaceLifts.comp_homeomorph hL' Ψ φ hΨ hφ hord
  exact ⟨{
    disjoint_cusp := T.disjoint_cusp
    cusp_neBot := T.cusp_neBot
    tendsto_cusp := T.tendsto_cusp
    exists_isPreconnected_cusp := T.exists_isPreconnected_cusp
    map_smul_cusp := T.map_smul_cusp
    exists_le_cusp := T.exists_le_cusp
    isQuotientCoveringMap := T.isQuotientCoveringMap
    exists_disc := T.exists_disc
    eq_one_of_smul_eq := T.eq_one_of_smul_eq
    eq_one_of_pow_eq_one := T.eq_one_of_pow_eq_one
    btw_smul := T.btw_smul
    label := fun s => T'.label (Sym2.map φ s)
    label_smul := hl.label_smul
    exists_smul_eq := hl.exists_smul_eq
    exists_label_eq := fun i => by
      obtain ⟨s, hs⟩ := T'.exists_label_eq i
      exact ⟨Sym2.map φ.symm s, by simpa [Sym2.map_map] using hs⟩
    label_eq_none_of_isDiag := hl.label_eq_none_of_isDiag
    not_crosses := hl.not_crosses
    finite_crosses := hl.finite_crosses
    exists_crosses := hl.exists_crosses
    exists_three := hl.exists_three
    exists_surface := ⟨n, lam, fun t => π' (φ t.1, φ t.2.1, φ t.2.2), hπ.label_eq, hπ.rotate,
      hπ.surj, hπ.eq_iff, hL⟩ },
    fun t => π' (φ t.1, φ t.2.1, φ t.2.2), hπ, hL⟩

/-- The corners of the lift of an ideal triangulation to a given Farey set are those of the
triangulation or those of its mirror image, as the cyclic order of the cusps requires. -/
theorem exists_hasFaceLifts (T : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    (lam : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι') :
    ∃ (L : FareySet.IdealTriangulation G p cusp ι')
      (mu : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι')
      (π : C × C × C → Fin n × Fin 3), (mu = lam ∨ mu = lam.mirrored) ∧
        IsCornerMap G L.label mu.side π ∧ HasFaceLifts p cusp L.label mu π := by
  have := connectedSpace_of_farey T
  have := locallyPathConnectedSpace_cover T lam
  obtain ⟨G₁, C₁, _, _, _, X₁, _, _, _, p₁, cusp₁, T₁, π₁, hπ₁, hL₁⟩ := exists_lift_of_surface lam
  obtain ⟨G₂, C₂, _, _, _, X₂, _, _, _, p₂, cusp₂, T₂, π₂, hπ₂, hL₂⟩ :=
    exists_lift_of_surface lam.mirrored
  have := locallyPathConnectedSpace_cover T₁ lam
  have := locallyPathConnectedSpace_cover T₂ lam
  obtain ⟨Ψ₁, ρ₁, φ₁, hΨ₁, -, hφ₁, hφρ₁⟩ := T.exists_homeomorph_mulEquiv_equiv T₁
  obtain ⟨Ψ₂, ρ₂, φ₂, hΨ₂, -, hφ₂, hφρ₂⟩ := T.exists_homeomorph_mulEquiv_equiv T₂
  rcases sbtw_symm_or T T₁ hπ₁ hL₁ Ψ₁ ρ₁ φ₁ hΨ₁ hφ₁ hφρ₁ with h₁ | h₁
  · obtain ⟨L, π, h⟩ := exists_hasFaceLifts_of_sbtw T T₁ hπ₁ hL₁ Ψ₁ ρ₁ φ₁ hΨ₁ hφ₁ hφρ₁ h₁
    exact ⟨L, lam, π, .inl rfl, h⟩
  rcases sbtw_symm_or T T₂ hπ₂ hL₂ Ψ₂ ρ₂ φ₂ hΨ₂ hφ₂ hφρ₂ with h₂ | h₂
  · obtain ⟨L, π, h⟩ := exists_hasFaceLifts_of_sbtw T T₂ hπ₂ hL₂ Ψ₂ ρ₂ φ₂ hΨ₂ hφ₂ hφρ₂ h₂
    exact ⟨L, lam.mirrored, π, .inr rfl, h⟩
  -- a face and its mirror image cannot both be clockwise
  exfalso
  have := T.isFareyAction
  obtain ⟨f, -, -⟩ := lam.exists_faceMap_eq (Classical.arbitrary {x : K // x ∉ P})
  obtain ⟨a, b, c, hc, hπc⟩ := hπ₁.surj (f, 0)
  obtain ⟨a', b', c', hc', hπc'⟩ := hπ₂.surj (f, 0)
  obtain ⟨l, hl, hlp, la, lb, lc⟩ := hL₁ _ _ _ hc
  obtain ⟨l', hl', hlp', la', lb', lc'⟩ := hL₂ _ _ _ hc'
  rw [hπc] at hlp la lb lc
  rw [hπc'] at hlp' la' lb' lc'
  have hne : idealTriangle.Nonempty :=
    ⟨_, sideAt_mem 0 (t := 1 / 2) (by norm_num) (by norm_num)⟩
  have : ContractibleSpace idealTriangle := convex_idealTriangle.contractibleSpace hne
  obtain ⟨g, hg⟩ := T.exists_smul_eq_lift (L := fun z => Ψ₁.symm (l z))
    (L' := fun z => Ψ₂.symm (l' (IdealTriangulation.mirror z))) (Ψ₁.symm.continuous.comp hl)
    (Ψ₂.symm.continuous.comp (hl'.comp IdealTriangulation.mirror.continuous)) fun z => by
      rw [← hΨ₁, ← hΨ₂, Ψ₁.apply_symm_apply, Ψ₂.apply_symm_apply, hlp, hlp',
        IdealTriangulation.mirrored_faceMap, IdealTriangulation.mirror_mirror]
  have vert : ∀ {j : Fin 3} {d : C₁} {d' : C₂}, Tendsto l (vertexFilter j) (cusp₁ d) →
      Tendsto l' (vertexFilter (1 - j)) (cusp₂ d') → g • φ₁.symm d = φ₂.symm d' := by
    intro j d d' hd hd'
    have := neBot_vertexFilter j
    exact T.eq_of_tendsto_cusp
      ((T.tendsto_smul_cusp g ((tendsto_symm_cusp Ψ₁ φ₁ hφ₁ d).comp hd)).congr hg)
      ((tendsto_symm_cusp Ψ₂ φ₂ hφ₂ d').comp (hd'.comp (tendsto_mirror_vertexFilter j)))
  have e₀ := vert la lb'
  have e₁ := vert lb la'
  have e₂ := vert lc lc'
  have s₁ := (sbtw_smul_iff g).2 (h₁ _ _ _ hc)
  rw [e₀, e₁, e₂] at s₁
  exact sbtw_asymm s₁ (h₂ _ _ _ hc').cyclic_left

/-- **Every ideal triangulation of the surface has a lift to a given Farey set.** The universal
cover and its cusps, in either of their two cyclic orders, serve all triangulations. -/
theorem exists_isGeometricLift (T : FareySet.IdealTriangulation G p cusp ι) {n : ℕ}
    (lam : Surface.IdealTriangulation {x : K // x ∉ P} (Fin n) ι') :
    ∃ L : FareySet.IdealTriangulation G p cusp ι', L.IsGeometricLift lam := by
  obtain ⟨L, mu, π, h, hπ, hL⟩ := exists_hasFaceLifts T lam
  refine ⟨L, n, mu, π, hπ, hL, fun e => ?_⟩
  rcases h with rfl | rfl
  exacts [rfl, lam.mirrored_edgeSet e]

/-! ### The edges read off the lifted arcs -/

/-- A lift of the inside of the path `γ` runs from one of the cusps `a` and `b` to the other. -/
def Joins (p : X → {x : K // x ∉ P}) (cusp : C → Filter X) (γ : I → K) (a b : C) : Prop :=
  ∃ u, IsLiftedArc p cusp γ u a b ∨ IsLiftedArc p cusp γ u b a

/-- The open interval is dense in the closed one. -/
theorem denseRange_toUnitInterval : DenseRange toUnitInterval := by
  intro t
  have h : (t : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact t.2
  rw [closure_subtype]
  convert h using 2
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact s.2
  · exact fun hx => ⟨toUnitInterval ⟨x, hx⟩, mem_range_self _, rfl⟩

/-- A path is the closure of its inside. -/
theorem closure_range_comp_toUnitInterval [T2Space K] {γ : I → K} (hγ : Continuous γ) :
    closure (range (γ ∘ toUnitInterval)) = range γ := by
  refine (closure_minimal (range_comp_subset_range _ _) (isCompact_range hγ).isClosed).antisymm ?_
  exact hγ.range_subset_closure_image_dense denseRange_toUnitInterval |>.trans
    (closure_mono (by rw [range_comp]))

variable [T2Space K] [CompactSpace K]

/-- **The labels of a lifted triangulation.** A pair of cusps carries the index of an edge
exactly when a lift of this edge joins the two cusps. -/
theorem label_eq_some_iff_joins (hP : P.Finite) {L : FareySet.IdealTriangulation G p cusp ι}
    {F : Type*} {mu : Surface.IdealTriangulation {x : K // x ∉ P} F ι} (h : L.IsGeometricLift mu)
    {γ : I → K} (hγ : Continuous γ) (h0 : γ 0 ∈ P) (h1 : γ 1 ∈ P)
    (hinj : ∀ s t, γ (toUnitInterval s) = γ (toUnitInterval t) → s = t) {i : ι}
    (hr : range (γ ∘ toUnitInterval) = Subtype.val '' mu.edgeSet i) (a b : C) :
    L.label s(a, b) = some i ↔ Joins p cusp γ a b := by
  have hmem : ∀ t, γ (toUnitInterval t) ∉ P := fun t => by
    obtain ⟨x, -, hx⟩ := hr ▸ mem_range_self (f := γ ∘ toUnitInterval) t
    rw [Function.comp_apply] at hx
    exact hx ▸ x.2
  have key : ∀ s, L.label s = some i → ∃ a b u, s = s(a, b) ∧ IsLiftedArc p cusp γ u a b := by
    intro s hs
    obtain ⟨n, mu₀, π, hπ, hL, he⟩ := h
    obtain ⟨f, k, rfl⟩ := mu₀.side_surjective i
    obtain ⟨a, b, u, rfl, hu, hup, hua, hub⟩ := exists_lift_of_label L hπ hL hs
    obtain ⟨γ₀, hγ₀, hr₀, h0', h1', hinj', hγ₀u⟩ := mu₀.exists_path_closure_edgeArc hP f k
    have hu' : IsLiftedArc p cusp γ₀ u a b := ⟨hu, fun t => by
      rw [hup, hγ₀u _ (toUnitInterval_ne_zero t) (toUnitInterval_ne_one t)]
      rfl, hua, hub⟩
    let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
    obtain ⟨e, he₀⟩ := L.isQuotientCoveringMap.surjective ⟨_, hmem t₀⟩
    obtain ⟨w, c, d, -, hw⟩ := L.exists_isLiftedArc hγ h0 h1 (fun t n0 n1 => by
      obtain ⟨r, rfl⟩ := exists_toUnitInterval_eq n0 n1
      exact hmem r) t₀ e (congrArg Subtype.val he₀)
    obtain ⟨g, hg⟩ := L.exists_smul_eq_of_range_eq hP hγ hγ₀ h0 h1 h0' h1' hinj (fun r t e => by
      rcases hinj' _ _ e with h | ⟨h, -⟩ | ⟨h, -⟩
      · exact Subtype.ext (congrArg (fun x : I => (x : ℝ)) h)
      · exact absurd h (toUnitInterval_ne_zero r)
      · exact absurd h (toUnitInterval_ne_one r))
      (by rw [← closure_range_comp_toUnitInterval hγ, hr, hr₀, he]) hw hu'
    exact ⟨g • c, g • d, _, hg.symm, L.isLiftedArc_smul hw g⟩
  constructor
  · intro hs
    obtain ⟨c, d, u, hcd, hu⟩ := key _ hs
    rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨u, .inl hu⟩
    · exact ⟨u, .inr hu⟩
  · rintro ⟨u, hu⟩
    obtain ⟨s, hs⟩ := L.exists_label_eq i
    obtain ⟨c, d, w, rfl, hw⟩ := key _ hs
    rcases hu with hu | hu
    · obtain ⟨g, -, rfl, rfl⟩ := L.exists_smul_eq_of_isLiftedArc hw hu
      exact (L.label_smul g s(c, d)).trans hs
    · obtain ⟨g, -, rfl, rfl⟩ := L.exists_smul_eq_of_isLiftedArc hw hu
      rw [Sym2.eq_swap]
      exact (L.label_smul g s(c, d)).trans hs

omit [CompactSpace K] in
/-- **A family of arcs between marked points keeps its cusps.** If a lift of the first arc runs
from the cusp `a` to the cusp `b`, then so does a lift of the last one. -/
theorem exists_isLiftedArc_of_family (T : FareySet.IdealTriangulation G p cusp ι) {H : I × I → K}
    (hH : Continuous H) (h0 : ∀ t, H (t, 0) ∈ P) (h1 : ∀ t, H (t, 1) ∈ P)
    (hint : ∀ t s, H (t, toUnitInterval s) ∉ P) {u : Ioo (0 : ℝ) 1 → X} {a b : C}
    (hu : IsLiftedArc p cusp (fun s => H (0, s)) u a b) :
    ∃ w, IsLiftedArc p cusp (fun s => H (1, s)) w a b := by
  let F : C(I × Ioo (0 : ℝ) 1, {x : K // x ∉ P}) := ⟨fun q => ⟨H (q.1, toUnitInterval q.2),
    hint _ _⟩, (hH.comp (continuous_fst.prodMk
      (continuous_toUnitInterval.comp continuous_snd))).subtype_mk _⟩
  have hp := T.isQuotientCoveringMap.isCoveringMap
  let u₀ : C(Ioo (0 : ℝ) 1, X) := ⟨u, hu.continuous⟩
  have hF0 : ∀ s, F (0, s) = p (u₀ s) := fun s => Subtype.ext (hu.proj_eq s).symm
  let L : C(I × Ioo (0 : ℝ) 1, X) := hp.liftHomotopy F u₀ hF0
  have hL : ∀ q, p (L q) = F q := congrFun (hp.liftHomotopy_lifts F u₀ hF0)
  have hL0 : ∀ s, L (0, s) = u s := hp.liftHomotopy_zero F u₀ hF0
  -- the cusp at an end of the interval
  have key : ∀ {x : ℝ} {y : I} {c : C}, Tendsto toUnitInterval
      (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x)) (𝓝 y) → (∀ t, H (t, y) ∈ P) →
      (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x)).NeBot →
      (∀ s ∈ comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x),
        ∃ t ∈ comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x), t ⊆ s ∧ IsPreconnected t) →
      Tendsto u (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x)) (cusp c) →
      Tendsto (fun s => L (1, s)) (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x)) (cusp c) := by
    intro x y c hxy hy hne hconn hc
    set l := comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝 x)
    set Φ : Ioo (0 : ℝ) 1 × I → X := fun q => L (q.2, q.1) with hΦ
    have hΦc : Continuous Φ := by fun_prop
    obtain ⟨d, hd⟩ := T.exists_le_cusp (map Φ (l ×ˢ ⊤)) inferInstance (by
      rw [tendsto_map'_iff]
      refine (hasBasis_cocompact.tendsto_right_iff).mpr fun Z hZ => ?_
      have hZc : IsClosed (Subtype.val '' Z) := (hZ.image continuous_subtype_val).isClosed
      have hev : ∀ᶠ s in 𝓝 y, ∀ t ∈ (univ : Set I), H (t, s) ∉ Subtype.val '' Z := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
        have hcont : ContinuousAt (fun z : I × I => H (z.2, z.1)) (y, t) := by fun_prop
        refine hcont.eventually (hZc.isOpen_compl.mem_nhds ?_)
        rintro ⟨z, -, hz⟩
        exact z.2 (hz ▸ hy t)
      refine mem_prod_top.2 ((hxy.eventually hev).mono fun s hs t hmem => ?_)
      rw [Function.comp_apply, hL] at hmem
      exact hs t (mem_univ t) ⟨_, hmem, rfl⟩) fun s hs => by
      rw [mem_map, mem_prod_top] at hs
      obtain ⟨t, ht, hts, htc⟩ := hconn _ hs
      refine ⟨Φ '' (t ×ˢ univ), image_mem_map (prod_mem_prod ht univ_mem), ?_,
        (htc.prod isPreconnected_univ).image Φ hΦc.continuousOn⟩
      rintro _ ⟨⟨r, t'⟩, ⟨hr, -⟩, rfl⟩
      exact hts hr t'
    have hle : ∀ t : I, Tendsto (fun s => L (t, s)) l (cusp d) := fun t =>
      (tendsto_map.comp (tendsto_id.prodMk tendsto_top)).mono_right hd
    have hcd : d = c := T.eq_of_tendsto_cusp ((hle 0).congr hL0) hc
    exact hcd ▸ hle 1
  refine ⟨fun s => L (1, s), by fun_prop, fun s => congrArg Subtype.val (hL (1, s)),
    key tendsto_toUnitInterval_zero h0 neBot_comap_zero (fun _ => exists_isPreconnected_comap_zero)
      hu.tendsto_zero,
    key tendsto_toUnitInterval_one h1 neBot_comap_one (fun _ => exists_isPreconnected_comap_one)
      hu.tendsto_one⟩

end Published.Links.Triangulation
