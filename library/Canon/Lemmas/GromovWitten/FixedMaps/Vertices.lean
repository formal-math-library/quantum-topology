/-
The vertices and covers of an assembled map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Numbering
import Canon.Lemmas.GromovWitten.FixedMaps.Uniqueness
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation

/-!
# The numbering of an assembled map

A stable map that is put together along a numbered graph has the vertices and the covers of this
graph, so it has one numbering.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.exists_hasNumbering`
* `GromovWitten.FixedMaps.HasNumbering.unique`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {f : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
  {j : Fin e → OnePoint ℂ → f.curve.carrier}

theorem endPoint_injective : Injective endPoint := by
  rintro (_ | _) (_ | _) h <;> simp_all [endPoint]

/-- A power map of the sphere takes the value `0` only at `0`, and `∞` only at `∞`. -/
theorem map_pow_eq_endPoint_iff {k : ℕ} (hk : 0 < k) {z : OnePoint ℂ} {s : Bool} :
    OnePoint.map (· ^ k) z = endPoint s ↔ z = endPoint s := by
  induction z using OnePoint.rec <;> cases s <;> simp [endPoint, hk.ne']

namespace IsAssembly

/-- On a cover only the ends lie over `0` and `∞`. -/
theorem toFun_cover_eq_iff (hA : IsAssembly Γ m C f i j) {k : Fin e} {z : OnePoint ℂ} {s : Bool} :
    f.toFun (j k z) = endPoint s ↔ z = endPoint s := by
  rw [(hA.cover k).2.2, map_pow_eq_endPoint_iff (Γ.degree_pos k)]

/-- A cover is a component. -/
theorem connectedComponent_cover (hA : IsAssembly Γ m C f i j) (k : Fin e) (z : OnePoint ℂ) :
    connectedComponent (j k z) = range (j k) := by
  have h := (hA.cover k).2.1
  exact (IsClopen.connectedComponent_subset ⟨(isCompact_range h.continuous).isClosed,
    h.isOpen_range⟩ (mem_range_self z)).antisymm
    ((isPreconnected_range h.continuous).subset_connectedComponent (mem_range_self z))

/-- The components of the curve of a vertex lie in it. -/
theorem connectedComponent_curve_subset (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ m v) (x : (C v).carrier) : connectedComponent (i v x) ⊆ range (i v) := by
  have h := (hA.curve v hv).2.1
  have := (C v).compactSpace
  exact IsClopen.connectedComponent_subset ⟨(isCompact_range h.continuous).isClosed,
    h.isOpen_range⟩ (mem_range_self x)

/-- A point over `0` or `∞` lies on the curve of a vertex or is the end of a cover. -/
theorem exists_part (hA : IsAssembly Γ m C f i j) {s : Bool} {x : f.curve.carrier}
    (hx : f.toFun x = endPoint s) :
    (∃ v, ¬ IsPoint Γ m v ∧ v.isRight = s ∧ x ∈ range (i v)) ∨ ∃ k, x = j k (endPoint s) := by
  obtain ⟨⟨v, y⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 x
  · exact .inl ⟨v, v.2, endPoint_injective (((hA.curve v v.2).2.2 y).symm.trans hx), y, rfl⟩
  · exact .inr ⟨k, congrArg (j k) (hA.toFun_cover_eq_iff.1 hx)⟩

/-- The curve of a vertex lies at one vertex of the map. -/
theorem mk_curve_eq (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (x y : (C v).carrier) :
    (Quot.mk _ ⟨i v x, (hA.curve v hv).2.2 x⟩ : f.Vertex (endPoint v.isRight)) =
      Quot.mk _ ⟨i v y, (hA.curve v hv).2.2 y⟩ := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ (C v).carrier
  have hF : Continuous fun u => decide
      ((Quot.mk _ ⟨i v x, (hA.curve v hv).2.2 x⟩ : f.Vertex (endPoint v.isRight)) =
        Quot.mk _ ⟨i v u, (hA.curve v hv).2.2 u⟩) := by
    refine ((IsLocallyConstant.iff_exists_open _).2 fun u => ⟨connectedComponent u,
      isOpen_connectedComponent, mem_connectedComponent, fun w hw => ?_⟩).continuous
    congr 2
    exact Quot.sound (.inl (congrArg (hA.curve v hv).2.1.continuous.connectedComponentsMap
      (ConnectedComponents.coe_eq_coe'.2 hw)))
  have h := constant_of_eq_on_nodePairs (C v) hF (fun z hz u hu w hw => ?_) x y
  · simpa using h
  · congr 2
    by_cases huw : u = w
    · subst huw; rfl
    · refine Quot.sound (.inr ((hA.mem_nodePairs _).2 (.inl ⟨v, hv, z, hz, ?_⟩)))
      rw [(Sym2.mem_and_mem_iff huw).1 ⟨hu, hw⟩, Sym2.map_mk]

/-- **The vertices of an assembled map** are those of its graph. -/
theorem exists_vertex (hA : IsAssembly Γ m C f i j) : ∃ V : f.curve.carrier → Fin a ⊕ Fin b,
    (∀ v, ¬ IsPoint Γ m v → ∀ x, V (i v x) = v) ∧
    (∀ s, V (j s.1 (endPoint s.2)) = slotVertex Γ m (.inl s)) ∧
    (∀ s x, f.toFun x = endPoint s → (V x).isRight = s) ∧
    ∀ s x y (hx : f.toFun x = endPoint s) (hy : f.toFun y = endPoint s),
      (Quot.mk _ ⟨x, hx⟩ : f.Vertex (endPoint s)) = Quot.mk _ ⟨y, hy⟩ ↔ V x = V y := by
  classical
  obtain ⟨E, hE, hE'⟩ := hA.exists_biholomorph
  let V : f.curve.carrier → Fin a ⊕ Fin b := fun x => Sum.elim (fun p => p.1.1)
    (fun p => slotVertex Γ m (.inl (p.1, decide (p.2 = ∞)))) (E.toEquiv.symm x)
  have h₁ (v) (hv : ¬ IsPoint Γ m v) (x) : V (i v x) = v := by
    rw [← hE ⟨v, hv⟩]
    simp [V]
  have h₂ (s) : V (j s.1 (endPoint s.2)) = slotVertex Γ m (.inl s) := by
    rw [← hE']
    obtain ⟨k, _ | _⟩ := s <;> simp [V, endPoint]
  have h₃ (s x) (hx : f.toFun x = endPoint s) : (V x).isRight = s := by
    obtain ⟨v, hv, hs, x, rfl⟩ | ⟨k, rfl⟩ := hA.exists_part hx
    · rw [h₁ v hv, hs]
    · rw [h₂ (k, s), isRight_slotVertex]
  refine ⟨V, h₁, h₂, h₃, fun s x y hx hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine congrArg (Quot.lift (fun x : {x // f.toFun x = endPoint s} => V x.1) ?_) h
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (h | h)
    · obtain ⟨v, hv, -, x, rfl⟩ | ⟨k, rfl⟩ := hA.exists_part hx
      · obtain ⟨y, rfl⟩ := hA.connectedComponent_curve_subset hv x
          (ConnectedComponents.coe_eq_coe'.1 h.symm)
        exact (h₁ v hv x).trans (h₁ v hv y).symm
      · obtain ⟨z, rfl⟩ := (hA.connectedComponent_cover k _).subset
          (ConnectedComponents.coe_eq_coe'.1 h.symm)
        exact congrArg (V ∘ j k) (hA.toFun_cover_eq_iff.1 hy).symm
    · obtain ⟨v, hv⟩ : ∃ v, ∀ w ∈ s(x, y), V w = v := by
        obtain ⟨v, hv, z, -, hz⟩ | ⟨v, t, s, hv, ht, hz⟩ | ⟨s, t, -, hst, -, hz⟩ :=
          (hA.mem_nodePairs _).1 h
        · refine ⟨v, fun w hw => ?_⟩
          rw [← hz] at hw
          obtain ⟨u, -, rfl⟩ := Sym2.mem_map.1 hw
          exact h₁ v hv u
        · refine ⟨v, fun w hw => ?_⟩
          rw [hz] at hw
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          exacts [h₁ v hv _, (h₂ s).trans (slotVertex_of_getElem? ht)]
        · refine ⟨slotVertex Γ m (.inl s), fun w hw => ?_⟩
          rw [hz] at hw
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          exacts [h₂ s, (h₂ t).trans hst.symm]
      exact (hv _ (Sym2.mem_mk_left _ _)).trans (hv _ (Sym2.mem_mk_right _ _)).symm
  · have key (v) (hv : ¬ IsPoint Γ m v) (u : (C v).carrier) (hs : v.isRight = s) (w)
        (hw : f.toFun w = endPoint s) (hwv : V w = v) : (Quot.mk _ ⟨w, hw⟩ : f.Vertex _) =
          Quot.mk _ ⟨i v u, ((hA.curve v hv).2.2 u).trans (congrArg _ hs)⟩ := by
      subst hs
      obtain ⟨v', hv', -, w, rfl⟩ | ⟨k, rfl⟩ := hA.exists_part hw
      · obtain rfl : v' = v := (h₁ v' hv' w).symm.trans hwv
        exact hA.mk_curve_eq hv w u
      · have hk := (h₂ (k, v.isRight)).symm.trans hwv
        obtain ⟨t, ht, hkt⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inl (k, v.isRight))
        rw [hk] at ht hkt
        rw [hA.length_slots v hv] at ht
        refine Eq.trans ?_ (hA.mk_curve_eq hv ((C v).mark ⟨t, ht⟩) u)
        exact (Quot.sound (.inr ((hA.mem_nodePairs _).2
          (.inr (.inl ⟨v, ⟨t, ht⟩, (k, v.isRight), hv, hkt, rfl⟩))))).symm
    by_cases hv : IsPoint Γ m (V x)
    · obtain ⟨v, hv', -, x, rfl⟩ | ⟨k, rfl⟩ := hA.exists_part hx
      · exact absurd hv (by rwa [h₁ v hv'])
      obtain ⟨v, hv', -, y, rfl⟩ | ⟨l, rfl⟩ := hA.exists_part hy
      · exact absurd hv (by rwa [h, h₁ v hv'])
      by_cases hkl : k = l
      · subst hkl; rfl
      have hk := h₂ (k, s)
      refine Quot.sound (.inr ((hA.mem_nodePairs _).2 (.inr (.inr ⟨(k, s), (l, s), by simpa,
        hk.symm.trans (h.trans (h₂ (l, s))), hk ▸ hv, rfl⟩))))
    · obtain ⟨u⟩ := nonempty_carrier (C (V x))
      exact (key _ hv u (h₃ s x hx) x hx rfl).trans (key _ hv u (h₃ s x hx) y hy h.symm).symm

/-- A cover is a component on which the map is not constant, and there are no others. -/
theorem exists_cover (hA : IsAssembly Γ m C f i j) : ∃ K : Fin e ≃ f.Cover,
    ∀ k z, ConnectedComponents.mk (j k z) = (K k).1 := by
  have h (k) (z w) : ConnectedComponents.mk (j k z) = ConnectedComponents.mk (j k w) :=
    ConnectedComponents.coe_eq_coe'.2 ((hA.connectedComponent_cover k w).symm ▸ mem_range_self z)
  refine ⟨.ofBijective (fun k => ⟨ConnectedComponents.mk (j k ∞), j k (endPoint false),
    j k (endPoint true), h .., h .., fun hf => ?_⟩) ⟨fun k l hkl => ?_, ?_⟩, fun k z => h ..⟩
  · rw [hA.toFun_cover_eq_iff.2 rfl, hA.toFun_cover_eq_iff.2 rfl] at hf
    exact absurd (endPoint_injective hf) (by simp)
  · obtain ⟨z, hz⟩ := (hA.connectedComponent_cover l ∞).subset
      (ConnectedComponents.coe_eq_coe'.1 (congrArg Subtype.val hkl))
    exact (congrArg Prod.fst (Sum.inr_injective
      (hA.bijective.1 (a₁ := .inr (l, z)) (a₂ := .inr (k, ∞)) hz))).symm
  · rintro ⟨_, x, y, rfl, hy, hxy⟩
    obtain ⟨⟨v, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 x
    · obtain ⟨y, rfl⟩ := hA.connectedComponent_curve_subset v.2 x
        (ConnectedComponents.coe_eq_coe'.1 hy)
      exact absurd (((hA.curve v v.2).2.2 x).trans ((hA.curve v v.2).2.2 y).symm) hxy
    · exact ⟨k, Subtype.ext (h ..)⟩

/-- **An assembled map has a numbering.** -/
theorem exists_hasNumbering (hA : IsAssembly Γ m C f i j) :
    ∃ ν : f.Numbering a b e, HasNumbering ν Γ m C i j := by
  obtain ⟨V, h₁, h₂, h₃, h⟩ := hA.exists_vertex
  obtain ⟨K, hK⟩ := hA.exists_cover
  have hex (v) : ∃ x, f.toFun x = endPoint v.isRight ∧ V x = v := by
    by_cases hv : IsPoint Γ m v
    · obtain ⟨s, rfl⟩ := hA.exists_slotVertex_eq hv
      exact ⟨_, hA.toFun_cover_eq_iff.2 (congrArg _ (isRight_slotVertex s).symm), h₂ s⟩
    · obtain ⟨u⟩ := nonempty_carrier (C v)
      exact ⟨i v u, (hA.curve v hv).2.2 u, h₁ v hv u⟩
  choose x hx hV using hex
  have hb {s ι} {c : ι → Fin a ⊕ Fin b} (hc : Injective c) (hcs : ∀ k, (c k).isRight = s)
      (hs : ∀ v : Fin a ⊕ Fin b, v.isRight = s → v ∈ range c) : Bijective fun k =>
        (Quot.mk _ ⟨x (c k), (hx _).trans (congrArg _ (hcs k))⟩ : f.Vertex (endPoint s)) := by
    refine ⟨fun k l hkl => hc ?_, ?_⟩
    · rw [← hV (c k), ← hV (c l), (h ..).1 hkl]
    · rintro ⟨y, hy⟩
      obtain ⟨k, hk⟩ := hs _ (h₃ s y hy)
      exact ⟨k, (h ..).2 ((hV _).trans hk)⟩
  let ν : f.Numbering a b e := ⟨.ofBijective _ (hb Sum.inl_injective (fun _ => rfl) (by simp)),
    .ofBijective _ (hb Sum.inr_injective (fun _ => rfl) (by simp)), K⟩
  have hν (v) : ν.vertex v = Quot.mk _ ⟨x v, hx v⟩ := by cases v <;> rfl
  refine ⟨ν, hK, fun s => ⟨hA.toFun_cover_eq_iff.2 (congrArg _ (isRight_slotVertex s).symm), ?_⟩,
    fun v hv u => ⟨(hA.curve v hv).2.2 u, ?_⟩⟩
  · rw [hν, h, h₂, hV]
  · rw [hν, h, h₁ v hv, hV]

/-- An isomorphism of maps carries the parts of one to the other. -/
theorem map (hA : IsAssembly Γ m C f i j) {f' : StableMap g (h + n) d}
    {H : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier} (hH : f.IsIso f' H) :
    IsAssembly Γ m C f' (fun v => H.toEquiv ∘ i v) fun k => H.toEquiv ∘ j k := by
  have hinj : Injective (Sym2.map H.toEquiv) := Sym2.map.injective H.toEquiv.injective
  refine ⟨hA.length_slots, fun v hv => ?_, fun k => ?_, ?_, fun z => ?_, fun v x y hv hx => ?_,
    fun y s hy hs => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hA.curve v hv
    exact ⟨H.mdifferentiable_toFun.comp h₁, (biholHomeomorph H).isOpenEmbedding.comp h₂,
      fun x => (hH.2.2 _).trans (h₃ x)⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hA.cover k
    exact ⟨H.mdifferentiable_toFun.comp h₁, (biholHomeomorph H).isOpenEmbedding.comp h₂,
      fun x => (hH.2.2 _).trans (h₃ x)⟩
  · refine (congrArg Bijective (funext ?_)).mp (H.toEquiv.bijective.comp hA.bijective)
    rintro (p | p) <;> rfl
  · obtain ⟨w, rfl⟩ : ∃ w, Sym2.map H.toEquiv w = z := ⟨Sym2.map H.toEquiv.symm z, by
      rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
    rw [← hH.1, hinj.mem_set_image, hA.mem_nodePairs]
    refine or_congr (exists_congr fun v => and_congr_right fun hv => ?_) (or_congr
      (exists_congr fun v => exists_congr fun x => exists_congr fun s => and_congr_right fun hv =>
        and_congr_right fun _ => ?_) (exists_congr fun s => exists_congr fun t =>
          and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_))
    · rw [Sym2.map_comp, image_comp, hinj.mem_set_image]
    · rw [comp_apply, comp_apply, ← Sym2.map_mk, hinj.eq_iff]
    · rw [comp_apply, comp_apply, ← Sym2.map_mk, hinj.eq_iff]
  · rw [← hH.2.1, hA.mark_curve v x y hv hx, comp_apply]
  · rw [← hH.2.1, hA.mark_cover y s hy hs, comp_apply]

end IsAssembly

namespace HasNumbering

variable {ν ν' : f.Numbering a b e}

/-- The parts have only one numbering. -/
theorem unique (h : HasNumbering ν Γ m C i j) (h' : HasNumbering ν' Γ m C i j)
    (hA : IsAssembly Γ m C f i j) : ν = ν' := by
  have key (v) : ν.vertex v = ν'.vertex v := by
    by_cases hv : IsPoint Γ m v
    · obtain ⟨s, rfl⟩ := hA.exists_slotVertex_eq hv
      exact (h.ends s).2.symm.trans (h'.ends s).2
    · obtain ⟨u⟩ := nonempty_carrier (C v)
      exact (h.curve v hv u).2.symm.trans (h'.curve v hv u).2
  exact Prod.ext (Equiv.ext fun k => key (.inl k)) (Prod.ext (Equiv.ext fun k => key (.inr k))
    (Equiv.ext fun k => Subtype.ext ((h.cover k ∞).symm.trans (h'.cover k ∞))))

/-- An automorphism carries the parts with a numbering to those with the other. -/
theorem smul (h : HasNumbering ν Γ m C i j) (σ : f.automorphisms) :
    HasNumbering (σ • ν) Γ m C (fun v => σ.1 ∘ i v) fun k => σ.1 ∘ j k := by
  have key {v : Fin a ⊕ Fin b} {x} (hx : f.LiesAt x (ν.vertex v)) :
      f.LiesAt (σ.1 x) ((σ • ν).vertex v) := by
    obtain ⟨hx, hv⟩ := hx
    refine ⟨(StableMap.toFun_automorphism σ x).trans hx, ?_⟩
    have : (σ • ν).vertex v = σ • ν.vertex v := by cases v <;> rfl
    rw [this, ← hv]
    rfl
  exact ⟨fun k z => congrArg (StableMap.continuous_automorphism σ).connectedComponentsMap
    (h.cover k z), fun s => key (h.ends s), fun v hv x => key (h.curve v hv x)⟩

end HasNumbering

end GromovWitten.FixedMaps
