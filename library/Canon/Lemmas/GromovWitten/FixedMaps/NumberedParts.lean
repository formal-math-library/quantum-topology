/-
A numbered fixed map determines its parts.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Existence
import Canon.Lemmas.GromovWitten.FixedMaps.Vertices
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Basic

/-!
# The parts of a numbered fixed map

The vertices and covers of a stable map are numbered.  If it is put together from stable curves and
covers with these numbers, then it determines the numbered graph and, up to isomorphism, the curves.

## Main results

* `GromovWitten.FixedMaps.HasNumbering.graph_eq`
* `GromovWitten.FixedMaps.HasNumbering.exists_isNodalIso`
-/

open Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ Γ' : FixedGraph g d h a b e} {m m' : Fin n → Fin a ⊕ Fin b}
  {N N' : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
  {C' : ∀ v, StableNodalCurve (Γ'.genus v) (N' v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {i' : ∀ v, (C' v).carrier → f.curve.carrier}
  {j j' : Fin e → OnePoint ℂ → f.curve.carrier} {ν : f.Numbering a b e}

/-- Different nodes have no branch in common. -/
theorem eq_of_mem_nodePairs {A : NodalCurve n} {z z' : Sym2 A.carrier} (hz : z ∈ A.nodePairs)
    (hz' : z' ∈ A.nodePairs) {x : A.carrier} (hx : x ∈ z) (hx' : x ∈ z') : z = z' := by
  obtain ⟨k, rfl⟩ := hz
  obtain ⟨l, rfl⟩ := hz'
  have key {k : Fin A.nodes} (h : x ∈ s((A.node k).1, (A.node k).2)) :
      ∃ b : Bool, x = if b then (A.node k).2 else (A.node k).1 := by
    rcases Sym2.mem_iff.1 h with h | h
    exacts [⟨false, h⟩, ⟨true, h⟩]
  obtain ⟨b, hb⟩ := key hx
  obtain ⟨b', hb'⟩ := key hx'
  obtain rfl : k = l :=
    congrArg Prod.fst (A.injective_branch (a₁ := (k, b)) (a₂ := (l, b')) (hb.symm.trans hb'))
  rfl

/-- The genus of a stable curve is determined by its normalisation and nodes. -/
theorem genus_eq_of_biholomorph {g' n' : ℕ} {A : StableNodalCurve g n} {B : StableNodalCurve g' n'}
    (φ : RiemannSurface.Biholomorph A.carrier B.carrier)
    (h : Sym2.map φ.toEquiv '' A.nodePairs = B.nodePairs) : g = g' := by
  have := finite_connectedComponents_carrier A
  have := finite_connectedComponents_carrier B
  have hn : A.nodes = B.nodes := by
    rw [← ncard_nodePairs, ← ncard_nodePairs, ← h,
      ncard_image_of_injective _ (Sym2.map.injective φ.toEquiv.injective)]
  have h₁ := genusDefect_eq_of_partition (ι := Unit) (X := fun _ => A.carrier)
    (i := fun _ => φ.toEquiv) (V := fun _ => ()) (fun _ => (biholHomeomorph φ).isOpenEmbedding)
    (φ.toEquiv.bijective.comp (Equiv.uniqueSigma fun _ : Unit => A.carrier).bijective)
    (fun _ _ => rfl) ()
  have h₂ := genusDefect_eq_of_partition (ι := Unit) (X := fun _ => B.carrier)
    (i := fun _ => id) (V := fun _ => ()) (fun _ => .id)
    (Equiv.uniqueSigma fun _ : Unit => B.carrier).bijective (fun _ _ => rfl) ()
  have := A.genus_eq
  have := B.genus_eq
  omega

/-- A point lies at one vertex. -/
theorem StableMap.LiesAt.vertex_inj {x : f.curve.carrier} {v w : Fin a ⊕ Fin b}
    (hv : f.LiesAt x (ν.vertex v)) (hw : f.LiesAt x (ν.vertex w)) : v = w := by
  obtain ⟨h, hv⟩ := hv
  obtain ⟨h', hw⟩ := hw
  have := endPoint_injective (h.symm.trans h')
  rcases v with v | v <;> rcases w with w | w
  · exact congrArg Sum.inl (ν.1.injective (hv.symm.trans hw))
  · simp at this
  · simp at this
  · exact congrArg Sum.inr (ν.2.1.injective (hv.symm.trans hw))

/-- A cover takes the value `1` as often as its degree says. -/
theorem IsAssembly.ncard_cover (hA : IsAssembly Γ m C f i j) (k : Fin e) :
    (range (j k) ∩ f.toFun ⁻¹' {((1 : ℂ) : OnePoint ℂ)}).ncard = Γ.degree k := by
  rw [← ncard_pow_eq (Γ.degree_pos k) one_ne_zero, ← ncard_image_of_injective _
    ((hA.cover k).2.1.injective.comp OnePoint.coe_injective)]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    rw [mem_preimage, (hA.cover k).2.2] at hz
    induction z using OnePoint.rec with
    | infty => exact absurd hz (OnePoint.infty_ne_coe _)
    | coe z => exact ⟨z, OnePoint.coe_injective hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨mem_range_self _, ((hA.cover k).2.2 _).trans (congrArg _ hz)⟩

namespace HasNumbering

/-- The covers are determined by the numbering. -/
theorem range_cover_eq (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') (k : Fin e) :
    range (j k) = range (j' k) := by
  rw [← hA.connectedComponent_cover k ∞, ← hA'.connectedComponent_cover k ∞]
  exact connectedComponent_eq_iff_mem.2 (ConnectedComponents.coe_eq_coe'.1
    ((hν.cover k ∞).trans (hν'.cover k ∞).symm))

/-- The ends of the covers are determined by the numbering. -/
theorem cover_endPoint_eq (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') (k : Fin e) (s : Bool) :
    j k (endPoint s) = j' k (endPoint s) := by
  obtain ⟨z, hz⟩ := (hν.range_cover_eq hν' hA hA' k).subset (mem_range_self (endPoint s))
  rw [← hz, hA'.toFun_cover_eq_iff.1 ((congrArg f.toFun hz).trans (hA.toFun_cover_eq_iff.2 rfl))]

/-- The marked points lie at their vertices. -/
theorem liesAt_mark (hν : HasNumbering ν Γ m C i j) (hA : IsAssembly Γ m C f i j)
    (y : Fin (h + n)) : f.LiesAt (f.curve.mark y) (ν.vertex (slotVertex Γ m (.inr y))) := by
  by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr y))
  · obtain ⟨s, hs⟩ := hA.exists_slotVertex_eq hv
    rw [hA.mark_cover y s hs.symm (hs ▸ hv), ← hs]
    exact hν.ends s
  · obtain ⟨x, hx, hy⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
    rw [hA.length_slots _ hv] at hx
    rw [hA.mark_curve _ ⟨x, hx⟩ y hv hy]
    exact hν.curve _ hv _

/-- The vertices of the special points are determined by the numbering. -/
theorem slotVertex_eq (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') :
    slotVertex Γ m = slotVertex Γ' m' := by
  ext1 (s | y)
  · have h := hν'.ends s
    rw [← hν.cover_endPoint_eq hν' hA hA'] at h
    exact (hν.ends s).vertex_inj h
  · exact (hν.liesAt_mark hA y).vertex_inj (hν'.liesAt_mark hA' y)

/-- The degrees are determined by the numbering. -/
theorem degree_eq (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') : Γ.degree = Γ'.degree := by
  ext k
  rw [← hA.ncard_cover, ← hA'.ncard_cover, hν.range_cover_eq hν' hA hA']

/-- The curve of a vertex is what lies at the vertex, but not on a cover. -/
theorem mem_range_curve_iff (hν : HasNumbering ν Γ m C i j) (hA : IsAssembly Γ m C f i j)
    {v : Fin a ⊕ Fin b} {x : f.curve.carrier} :
    (¬ IsPoint Γ m v ∧ x ∈ range (i v)) ↔
      f.LiesAt x (ν.vertex v) ∧ ∀ k, x ∉ range (j k) := by
  constructor
  · rintro ⟨hv, x, rfl⟩
    refine ⟨hν.curve v hv x, ?_⟩
    rintro k ⟨z, hz⟩
    cases hA.bijective.1 (a₁ := .inr (k, z)) (a₂ := .inl ⟨⟨v, hv⟩, x⟩) hz
  · rintro ⟨hx, hk⟩
    obtain ⟨⟨w, x⟩ | ⟨k, z⟩, rfl⟩ := hA.bijective.2 x
    · obtain rfl := hx.vertex_inj (hν.curve w w.2 x)
      exact ⟨w.2, x, rfl⟩
    · exact absurd ⟨z, rfl⟩ (hk k)

/-- The curve of a vertex is determined by the numbering. -/
theorem curve_iff (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') {v : Fin a ⊕ Fin b}
    {x : f.curve.carrier} :
    (¬ IsPoint Γ m v ∧ x ∈ range (i v)) ↔ ¬ IsPoint Γ' m' v ∧ x ∈ range (i' v) := by
  rw [hν.mem_range_curve_iff hA, hν'.mem_range_curve_iff hA']
  exact and_congr_right fun _ => forall_congr' fun k => by rw [hν.range_cover_eq hν' hA hA' k]

/-- A vertex is a point if only covers lie at it. -/
theorem isPoint_iff (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') {v : Fin a ⊕ Fin b} :
    IsPoint Γ m v ↔ IsPoint Γ' m' v := by
  obtain ⟨x⟩ := nonempty_carrier (C v)
  obtain ⟨x'⟩ := nonempty_carrier (C' v)
  refine not_iff_not.1 ⟨fun hv => ?_, fun hv => ?_⟩
  exacts [((hν.curve_iff hν' hA hA').1 ⟨hv, mem_range_self x⟩).1,
    ((hν.curve_iff hν' hA hA').2 ⟨hv, mem_range_self x'⟩).1]

end HasNumbering

/-- A point has genus `0`. -/
theorem IsAssembly.genus_eq_zero (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b}
    (hv : IsPoint Γ m v) : (Γ.genus v : ℕ) = 0 := by
  obtain ⟨s, hs⟩ := hA.exists_slotVertex_eq hv
  have := List.length_pos_of_mem (mem_slots.2 hs)
  rw [IsPoint] at hv
  omega

/-- The nodes of the curve of a vertex are those nodes of the map that lie on it. -/
theorem IsAssembly.mem_nodePairs_curve (hA : IsAssembly Γ m C f i j) {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ m v) {z : Sym2 (C v).carrier} :
    Sym2.map (i v) z ∈ f.curve.nodePairs ↔ z ∈ (C v).nodePairs := by
  have hj (s : Fin e × Bool) : j s.1 (endPoint s.2) ∉ Sym2.map (i v) z := fun h => by
    obtain ⟨x, -, hx⟩ := Sym2.mem_map.1 h
    cases hA.bijective.1 (a₁ := .inl ⟨⟨v, hv⟩, x⟩) (a₂ := .inr (s.1, endPoint s.2)) hx
  refine ⟨fun h => ?_, fun h => (hA.mem_nodePairs _).2 (.inl ⟨v, hv, z, h, rfl⟩)⟩
  obtain ⟨w, hw, z', hz', h⟩ | ⟨w, x, s, hw, -, h⟩ | ⟨s, t, -, -, -, h⟩ := (hA.mem_nodePairs _).1 h
  · obtain rfl : w = v := by
      induction z' using Sym2.ind with | _ x y
      obtain ⟨u, -, hu⟩ : ∃ u ∈ z, i v u = i w x := by
        rw [← Sym2.mem_map, ← h, Sym2.map_mk]
        exact Sym2.mem_mk_left _ _
      exact (congrArg (fun p : {v // ¬ IsPoint Γ m v} => p.1) (congrArg Sigma.fst (Sum.inl_injective
        (hA.bijective.1 (a₁ := .inl ⟨⟨v, hv⟩, u⟩) (a₂ := .inl ⟨⟨w, hw⟩, x⟩) hu)))).symm
    rwa [← Sym2.map.injective (hA.curve w hv).2.1.injective h]
  · exact absurd (h ▸ Sym2.mem_mk_right _ _) (hj s)
  · exact absurd (h ▸ Sym2.mem_mk_left _ _) (hj s)

namespace HasNumbering

/-- **The curve of a vertex** is determined by the numbering, up to isomorphism. -/
theorem exists_biholomorph (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') {v : Fin a ⊕ Fin b}
    (hv : ¬ IsPoint Γ m v) :
    ∃ φ : RiemannSurface.Biholomorph (C v).carrier (C' v).carrier,
      (∀ x, i' v (φ.toEquiv x) = i v x) ∧
        Sym2.map φ.toEquiv '' (C v).nodePairs = (C' v).nodePairs := by
  have hv' : ¬ IsPoint Γ' m' v := mt (hν.isPoint_iff hν' hA hA').2 hv
  have := nonempty_carrier (C' v)
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_range_eq (hA.curve v hv).1 (hA.curve v hv).2.1
    (hA'.curve v hv').1 (hA'.curve v hv').2.1 (ext fun x => by
      simpa [hv, hv'] using hν.curve_iff hν' hA hA' (v := v) (x := x))
  refine ⟨φ, hφ, ext fun z => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w, Sym2.map φ.toEquiv w = z := ⟨Sym2.map φ.toEquiv.symm z, by
    rw [Sym2.map_map, Equiv.self_comp_symm, Sym2.map_id, id]⟩
  rw [(Sym2.map.injective φ.toEquiv.injective).mem_set_image, ← hA.mem_nodePairs_curve hv,
    ← hA'.mem_nodePairs_curve hv', Sym2.map_map, show i' v ∘ φ.toEquiv = i v from funext hφ]

/-- **The numbered graph** is determined by the numbering. -/
theorem graph_eq (hν : HasNumbering ν Γ m C i j) (hν' : HasNumbering ν Γ' m' C' i' j')
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ' m' C' f i' j') : Γ = Γ' ∧ m = m' := by
  have hs := hν.slotVertex_eq hν' hA hA'
  have hends : Γ.ends = Γ'.ends := funext fun k => Prod.ext
    (Sum.inl_injective (congrFun hs (.inl (k, false))))
    (Sum.inr_injective (congrFun hs (.inl (k, true))))
  have hleg : Γ.leg = Γ'.leg := funext fun y => by
    simpa [slotVertex] using congrFun hs (.inr (y.castAdd n))
  have hm : m = m' := funext fun y => by simpa [slotVertex] using congrFun hs (.inr (y.natAdd h))
  have hdeg := hν.degree_eq hν' hA hA'
  have hgenus : Γ.genus = Γ'.genus := by
    ext v
    by_cases hv : IsPoint Γ m v
    · rw [hA.genus_eq_zero hv, hA'.genus_eq_zero ((hν.isPoint_iff hν' hA hA').1 hv)]
    · obtain ⟨φ, -, hφ⟩ := hν.exists_biholomorph hν' hA hA' hv
      exact genus_eq_of_biholomorph φ hφ
  cases Γ
  cases Γ'
  simp_all

/-- **The curves at the vertices** are determined by the numbering, up to isomorphism. -/
theorem exists_isNodalIso {B : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
    {k : ∀ v, (B v).carrier → f.curve.carrier} (hν : HasNumbering ν Γ m C i j)
    (hν' : HasNumbering ν Γ m B k j') (hA : IsAssembly Γ m C f i j)
    (hA' : IsAssembly Γ m B f k j') {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) :
    ∃ φ, IsNodalIso (C v) (B v) φ ∧ ∀ x, k v (φ.toEquiv x) = i v x := by
  obtain ⟨φ, hφ, hn⟩ := hν.exists_biholomorph hν' hA hA' hv
  refine ⟨φ, ⟨hn, fun x => (hA'.curve v hv).2.1.injective ?_⟩, hφ⟩
  have hx : (x : ℕ) < (slots Γ m v).length := by
    rw [hA.length_slots v hv]
    exact x.2
  have hs := List.getElem?_eq_getElem hx
  rw [hφ]
  cases h : (slots Γ m v)[(x : ℕ)] with
  | inr y => rw [← hA.mark_curve v x y hv (hs.trans (by rw [h])),
      ← hA'.mark_curve v x y hv (hs.trans (by rw [h]))]
  | inl s =>
    have hz := (hA.mem_nodePairs _).2 (.inr (.inl ⟨v, x, s, hv, hs.trans (by rw [h]), rfl⟩))
    have hz' := (hA'.mem_nodePairs _).2 (.inr (.inl ⟨v, x, s, hv, hs.trans (by rw [h]), rfl⟩))
    rw [← hν.cover_endPoint_eq hν' hA hA'] at hz'
    exact Sym2.congr_left.1 (eq_of_mem_nodePairs hz' hz (Sym2.mem_mk_right _ _)
      (Sym2.mem_mk_right _ _))

end HasNumbering

end GromovWitten.FixedMaps
