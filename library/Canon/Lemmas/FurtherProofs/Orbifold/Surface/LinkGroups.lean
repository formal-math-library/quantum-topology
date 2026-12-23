/-
The groups of the links in a 3-manifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Append
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillSurfaces

/-!
# The groups of links

The links in a 3-manifold which are a given one on an open set have closed three-orbifolds.  Two
orbifolds of one link have the same homology, and the isomorphism commutes with the maps of
surfaces.  One orbifold for each link gives the groups of the links.

## Main definition

* `FurtherProofs.Orbifold.Ground.linkGroups`: the groups of the links.

## Main results

* `FurtherProofs.Orbifold.Ground.LinkSlice.exists_addEquiv`: **two orbifolds of one link**.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold.Ground

open SingularCube (IsSurface LinkGroups stillSurface mem_stillSurface_iff)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}

namespace LinkSlice

variable {K K' K'' : G.LinkSlice FloerSlice} {D D' : Set (ℝ × Y)} {a b c d : ℝ}

section

variable {m n : K.slice.homology →+ K'.slice.homology}
  {m' : K'.slice.homology →+ K''.slice.homology} {m'' : K.slice.homology →+ K''.slice.homology}

/-- The map of a surface depends on the surface between its times. -/
theorem IsMap.congr (h : K.IsMap K' D a b m)
    (hD : ∀ p : ℝ × Y, p.1 ∈ Icc a b → (p ∈ D ↔ p ∈ D')) : K.IsMap K' D' a b m := by
  obtain ⟨X, ⟨hab, E, hE, hJ, hED, hX⟩, hm⟩ := h
  exact ⟨X, ⟨hab, E, hE, hJ, fun p hp => (hED p hp).trans (hD p hp), hX⟩, hm⟩

theorem IsMap.of_smul (h : K.IsMap K' D a b m) (hn : ∃ s : ℤˣ, ∀ x, n x = s • m x) :
    K.IsMap K' D a b n := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨X, hX, hm⟩ := h
  obtain rfl : n = (s : ℤ) • m := AddMonoidHom.ext hs
  exact ⟨X, hX, hm.smul s⟩

variable [ConnectedSpace Y]

/-- The map of a surface is unique up to the sign. -/
theorem IsMap.exists_eq (h : K.IsMap K' D a b m) (h' : K.IsMap K' D a b n) :
    ∃ s : ℤˣ, ∀ x, n x = s • m x :=
  h.exists_eq_of_time (τ := id) contDiff_id (fun t => by rw [deriv_id]; exact one_pos) h'
    fun _ _ _ => .rfl

/-- **Composites.** -/
theorem IsMap.comp (h : K.IsMap K' D a b m) (h' : K'.IsMap K'' D b c m')
    (h'' : K.IsMap K'' D a c m'') : K.IsMap K'' D a c (m'.comp m) :=
  h''.of_smul (h.exists_apply_eq h' h'')

end

/-- The link of a slice is that of the ground near the region. -/
theorem isLink (K : G.LinkSlice FloerSlice) :
    SingularCube.IsLink (G.link.agreeSet K.link) G.link.zeros K.link.zeros :=
  ⟨K.link.isSubmanifoldAt, fun hy => (ConeStructure.mem_zeros_iff_of_mem_agreeSet hy).symm⟩

variable [ConnectedSpace Y]

/-- The maps of the products of intervals with a link, between two slices of the link. -/
theorem exists_isMap_prod (hK : K'.link.zeros = K.link.zeros) (hab : a < b) :
    ∃ m, K.IsMap K' (univ ×ˢ K.link.zeros) a b m := by
  refine exists_isMap (G.link.isOpen_agreeSet K.link) K.subset_agreeSet ?_
  rw [hK]
  exact K.isLink.isSurface hab

/-- They do not depend on the interval. -/
theorem IsMap.of_prod {m : K.slice.homology →+ K'.slice.homology}
    (h : K.IsMap K' (univ ×ˢ K.link.zeros) a b m) (hK : K'.link.zeros = K.link.zeros)
    (hcd : c < d) : K.IsMap K' (univ ×ˢ K.link.zeros) c d m := by
  obtain ⟨n, hn⟩ := exists_isMap_prod hK hcd
  have hab : a < b := by
    obtain ⟨X, hX, -⟩ := h
    exact hX.1
  refine hn.of_smul (hn.exists_eq_of_time (D' := univ ×ˢ K.link.zeros)
    (τ := fun t => a + (b - a) / (d - c) * (t - c)) (by fun_prop) (fun t => ?_) ?_
      fun _ _ _ => .rfl)
  · rw [deriv_const_add, deriv_const_mul_field, deriv_sub_const_fun, deriv_id'', mul_one]
    exact div_pos (sub_pos.2 hab) (sub_pos.2 hcd)
  · convert h using 1
    · rw [sub_self, mul_zero, add_zero]
    · rw [div_mul_cancel₀ _ (sub_pos.2 hcd).ne', add_sub_cancel]

/-- **The identity** is the map of a product. -/
theorem isMap_id (K : G.LinkSlice FloerSlice) (hab : a < b) :
    K.IsMap K (univ ×ˢ K.link.zeros) a b (.id _) := by
  obtain ⟨m, hm⟩ := exists_isMap_prod (K := K) rfl hab
  obtain ⟨s, hs⟩ := hm.exists_eq_smul fun _ _ _ => and_iff_right trivial
  exact hm.of_smul ⟨s, fun x => by rw [hs, smul_smul, Int.units_mul_self, one_smul]; rfl⟩

/-- **Two orbifolds of one link** have the same homology. -/
theorem exists_addEquiv (hK : K'.link.zeros = K.link.zeros) :
    ∃ e : K.slice.homology ≃+ K'.slice.homology,
      K.IsMap K' (univ ×ˢ K.link.zeros) 0 1 (e : K.slice.homology →+ K'.slice.homology) := by
  obtain ⟨m, hm⟩ := exists_isMap_prod hK one_pos
  obtain ⟨n, hn⟩ := exists_isMap_prod hK.symm one_pos
  have h1 (K K' : G.LinkSlice FloerSlice) (hK : K'.link.zeros = K.link.zeros)
      (m : K.slice.homology →+ K'.slice.homology) (n : K'.slice.homology →+ K.slice.homology)
      (hm : K.IsMap K' (univ ×ˢ K.link.zeros) 0 1 m)
      (hn : K'.IsMap K (univ ×ˢ K'.link.zeros) 0 1 n) : ∃ s : ℤˣ, ∀ x, n (m x) = s • x := by
    have hn' := hn.of_prod hK.symm one_lt_two
    rw [hK] at hn'
    exact hm.exists_apply_eq hn' (K.isMap_id two_pos)
  obtain ⟨s, hs⟩ := h1 K K' hK m n hm hn
  obtain ⟨t, ht⟩ := h1 K' K hK.symm n m hn hm
  refine ⟨.ofBijective m ⟨fun x y hxy => ?_, fun y => ⟨n (t • y), ?_⟩⟩, hm⟩
  · have h2 := congrArg n hxy
    rw [hs, hs] at h2
    exact smul_left_cancel s h2
  · rw [ht, smul_smul, Int.units_mul_self, one_smul]

/-- **The isomorphisms commute with the maps of surfaces.** -/
theorem IsMap.comp_prod {P P' : G.LinkSlice FloerSlice} {O : Set Y} (hO : IsOpen O)
    (hGO : closure G.region ⊆ O) (hD : IsSurface O G.link.zeros D a b K.link.zeros P.link.zeros)
    (hK : K'.link.zeros = K.link.zeros) (hP : P'.link.zeros = P.link.zeros)
    {e : K.slice.homology →+ K'.slice.homology} (he : K.IsMap K' (univ ×ˢ K.link.zeros) 0 1 e)
    {e' : P.slice.homology →+ P'.slice.homology} (he' : P.IsMap P' (univ ×ˢ P.link.zeros) 0 1 e')
    {m : K.slice.homology →+ P.slice.homology} (hm : K.IsMap P D a b m)
    {n : K'.slice.homology →+ P'.slice.homology} (hn : K'.IsMap P' D a b n) :
    ∃ s : ℤˣ, ∀ x, n (e x) = s • e' (m x) := by
  have hab := hD.lt
  have h1 (p : ℝ × Y) (hp : p.1 ∈ Icc a b) : p ∈ D ↔ p ∈ stillSurface D a b :=
    (mem_stillSurface_iff hp).symm
  have h2 (p : ℝ × Y) (hp : p.1 ∈ Icc (a - 1) a) :
      p ∈ univ ×ˢ K.link.zeros ↔ p ∈ stillSurface D a b := by
    show _ ↔ (max a (min b p.1), p.2) ∈ D
    rw [min_eq_right (hp.2.trans hab.le), max_eq_left hp.2, hD.eventually_left.self_of_nhds]
    exact and_iff_right trivial
  have h3 (p : ℝ × Y) (hp : p.1 ∈ Icc b (b + 1)) :
      p ∈ univ ×ˢ P.link.zeros ↔ p ∈ stillSurface D a b := by
    show _ ↔ (max a (min b p.1), p.2) ∈ D
    rw [min_eq_left hp.1, max_eq_right hab.le, hD.eventually_right.self_of_nhds]
    exact and_iff_right trivial
  have h4 {Q Q' : G.LinkSlice FloerSlice} (hQ : Q.link.zeros = K.link.zeros)
      (hQ' : Q'.link.zeros = P.link.zeros) {c d : ℝ} (hc : c ≤ a) (hd : b ≤ d) :
      ∃ m, Q.IsMap Q' (stillSurface D a b) c d m := exists_isMap hO hGO (by
    rw [hQ, hQ']
    exact hD.isSurface_stillSurface hc hd)
  obtain ⟨k, hk⟩ := h4 (Q := K) (Q' := P') rfl hP (c := a - 1) (d := b) (by linarith) le_rfl
  obtain ⟨l, hl⟩ := h4 (Q := K) (Q' := P') rfl hP (c := a - 1) (d := b + 1) (by linarith)
    (by linarith)
  obtain ⟨k', hk'⟩ := h4 (Q := K) (Q' := P) rfl rfl (c := a - 1) (d := b) (by linarith) le_rfl
  have h5 := (((he.of_prod hK (sub_one_lt a)).congr h2).comp (hn.congr h1) hk).comp
    ((P'.isMap_id (lt_add_one b)).congr fun p hp => by rw [hP, h3 p hp]) hl
  have h6 := ((((K.isMap_id (sub_one_lt a)).congr h2).comp (hm.congr h1) hk').comp
    ((he'.of_prod hP (lt_add_one b)).congr h3) hl)
  exact h6.exists_eq h5

end LinkSlice

variable [ConnectedSpace Y] {O U L₀ : Set Y}

/-- **The groups of the links** which are `L₀` on the set `U`, with an orbifold `σ L` for each link
`L`. -/
def linkGroups (hO : IsOpen O) (hGO : closure G.region ⊆ O) (hOU : O ⊆ U)
    (hL₀ : ∀ y ∈ O, y ∈ L₀ ↔ y ∈ G.link.zeros) (σ : Set Y → G.LinkSlice FloerSlice)
    (hσ : ∀ L, SingularCube.IsLink U L₀ L → (σ L).link.zeros = L) : LinkGroups U L₀ where
  Group L := (σ L).slice.homology
  IsMap D a b L L' m := IsSurface U L₀ D a b L L' ∧ (σ L).IsMap (σ L') D a b m
  isSurface h := h.1
  exists_isMap {D a b L L'} h := by
    have h1 : IsSurface O G.link.zeros D a b (σ L).link.zeros (σ L').link.zeros := by
      rw [hσ L ⟨h.isSubmanifoldAt_left, h.mem_left_iff⟩,
        hσ L' ⟨h.isSubmanifoldAt_right, h.mem_right_iff⟩]
      exact ⟨h.lt, h.isSubmanifoldAt, fun {p} hp hpO => (h.mem_iff hp (hOU hpO)).trans (hL₀ _ hpO),
        h.eventually_left, h.eventually_right, h.eq_empty⟩
    exact (LinkSlice.exists_isMap hO hGO h1).imp fun m hm => ⟨h, hm⟩
  exists_eq_of_diffeomorph j h h' hj hjD := h.2.exists_eq_of_diffeomorph h'.2 hO hGO j
    (fun p hp => hj p (hp.imp_right fun h => hOU h)) hjD
  exists_eq_of_time hτ hτ' h h' hD := h.2.exists_eq_of_time hτ hτ' h'.2 hD
  exists_eq_smul {D a b L m} h hD := h.2.exists_eq_smul (by
    rwa [hσ L ⟨h.1.isSubmanifoldAt_left, h.1.mem_left_iff⟩])
  exists_apply_eq h h' h'' := h.2.exists_apply_eq h'.2 h''.2

end FurtherProofs.Orbifold.Ground
