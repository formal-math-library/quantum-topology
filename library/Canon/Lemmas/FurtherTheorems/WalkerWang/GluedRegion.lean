/-
Glued spaces without some of their cells.
-/
import Canon.Lemmas.Checks.CellulationManifold
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# Glued spaces without some of their cells

In a space glued from tetrahedra along changes of flags we leave out the open cells round some of
the last vertices. If the rest is homeomorphic to a compact domain in three-space, then the
triangles round these vertices are the frontier of the domain.

## Main definitions

* `FurtherTheorems.WalkerWang.keptPart`: the space without the open cells of some flags.

## Main results

* `FurtherTheorems.WalkerWang.apply_mem_frontier`: the triangles of these flags go to the frontier.
* `FurtherTheorems.WalkerWang.change_three_notMem`: no triangle has such flags on both sides.
-/

open Function LatticeConjectures LatticeConjectures.SimplexGluing Set Topology

namespace FurtherTheorems.WalkerWang

variable {Φ : Type*} (c : Fin 4 → Φ → Φ) (O : Set Φ)

/-- The glued space without the open cells of the flags in `O`: of their tetrahedra only the facets
opposite to the last vertex are kept. -/
def keptPart : Set (Space c) :=
  {y | ∃ f t, y = mk c f t ∧ (f ∈ O → (t : Fin 4 → ℝ) 3 = 0)}

variable {c O}

/-- Flags joined by changes that respect a set are both in it or both outside. -/
theorem mem_iff_of_changeSetoid (hO : ∀ i ≠ 3, ∀ f, c i f ∈ O ↔ f ∈ O) {S : Set (Fin 4)}
    (hS : 3 ∉ S) {f g : Φ} (h : changeSetoid c S f g) : f ∈ O ↔ g ∈ O :=
  iff_of_eq (changeSetoid_induction c (· ∈ O)
    (fun i hi f => propext (hO i (fun e => hS (e ▸ hi)) f)) h)

/-- Which points of a tetrahedron are kept. -/
theorem mk_mem_keptPart_iff (hO : ∀ i ≠ 3, ∀ f, c i f ∈ O ↔ f ∈ O) (f : Φ)
    (t : stdSimplex ℝ (Fin 4)) : mk c f t ∈ keptPart c O ↔ (f ∈ O → (t : Fin 4 → ℝ) 3 = 0) := by
  refine ⟨fun ⟨g, u, h, hg⟩ hf => ?_, fun h => ⟨f, t, rfl, h⟩⟩
  obtain ⟨rfl, hfg⟩ := (mk_eq_iff c f g t u).1 h
  by_contra h3
  exact h3 (hg ((mem_iff_of_changeSetoid hO h3 hfg).1 hf))

/-- Flags joined by one involution are equal or neighbours. -/
theorem eq_or_eq_of_changeSetoid {ι : Type*} {d : ι → Φ → Φ} {k : ι} (hk : Involutive (d k))
    {S : Set ι} (hS : ∀ i ∈ S, i = k) {f g : Φ} (h : changeSetoid d S f g) :
    g = f ∨ g = d k f := by
  refine (iff_of_eq (changeSetoid_induction d (fun g => g = f ∨ g = d k f) (fun i hi g => ?_) h)).1
    (Or.inl rfl)
  obtain rfl := hS i hi
  refine propext ⟨?_, ?_⟩
  · rintro (h | h)
    · exact Or.inr (hk.eq_iff.1 h)
    · exact Or.inl (hk.injective h)
  · rintro (rfl | rfl)
    · exact Or.inr rfl
    · exact Or.inl (hk f)

/-- The points next to the triangle of a flag: the first three coordinates are positive. -/
def triangleStar (c : Fin 4 → Φ → Φ) (f : Φ) : Set (Space c) :=
  {y | 0 < cellCoordinate c {0, 1, 2} (Quotient.mk _ f) y}

/-- It is open. -/
theorem isOpen_triangleStar (f : Φ) : IsOpen (triangleStar c f) :=
  isOpen_lt continuous_const (continuous_cellCoordinate c _ _)

/-- The flags next to the triangle of `f` are `f` and its neighbour. -/
theorem mk_mem_triangleStar_iff (h3 : Involutive (c 3)) (f g : Φ) (t : stdSimplex ℝ (Fin 4)) :
    mk c g t ∈ triangleStar c f ↔ (g = f ∨ g = c 3 f) ∧ 0 < t.1 0 ∧ 0 < t.1 1 ∧ 0 < t.1 2 := by
  classical
  have hS : ∀ i : Fin 4, i ∉ ({0, 1, 2} : Finset (Fin 4)) ↔ i = 3 := by decide
  have hfg : Quotient.mk (changeSetoid c {i | i ∉ ({0, 1, 2} : Finset (Fin 4))}) g =
      Quotient.mk _ f ↔ g = f ∨ g = c 3 f := by
    refine ⟨fun h => eq_or_eq_of_changeSetoid h3 (fun i hi => (hS i).1 hi)
      (Quotient.exact h.symm), ?_⟩
    rintro (rfl | rfl)
    · rfl
    · exact (Quotient.sound (changeSetoid_change c ((hS 3).2 rfl) f)).symm
  have hprod : ∏ i ∈ ({0, 1, 2} : Finset (Fin 4)), (t : Fin 4 → ℝ) i =
      t.1 0 * (t.1 1 * t.1 2) := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    rfl
  have h0 := fun i => t.2.1 i
  change 0 < cellCoordinate c {0, 1, 2} _ _ ↔ _
  rw [cellCoordinate_mk, ← hfg, hprod]
  split_ifs with h
  · refine ⟨fun hpos => ⟨h, ?_⟩, fun hpos => mul_pos hpos.2.1 (mul_pos hpos.2.2.1 hpos.2.2.2)⟩
    have hne := mul_ne_zero_iff.1 hpos.ne'
    exact ⟨(h0 0).lt_of_ne' hne.1, (h0 1).lt_of_ne' (mul_ne_zero_iff.1 hne.2).1,
      (h0 2).lt_of_ne' (mul_ne_zero_iff.1 hne.2).2⟩
  · exact ⟨fun hpos => absurd hpos (lt_irrefl 0), fun hpos => absurd hpos.1 h⟩

section Domain

variable (hO : ∀ i ≠ 3, ∀ f, c i f ∈ O ↔ f ∈ O) (h3 : Involutive (c 3))
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 3) {A : Set E} (hA : IsClosed A) (e : keptPart c O ≃ₜ A)

include hO h3 hE hA in
/-- The triangles of the flags that are left out lie in the frontier of the domain. -/
theorem apply_mem_frontier {f : Φ} (hf : f ∈ O) {t : stdSimplex ℝ (Fin 4)} (ht3 : t.1 3 = 0)
    (ht0 : 0 < t.1 0) (ht1 : 0 < t.1 1) (ht2 : 0 < t.1 2) (hy : mk c f t ∈ keptPart c O) :
    (e ⟨mk c f t, hy⟩ : E) ∈ frontier A := by
  classical
  rw [hA.frontier_eq]
  refine ⟨(e _).2, fun hint => ?_⟩
  let back : E → Space c := fun x => if h : x ∈ A then (e.symm ⟨x, h⟩ : Space c) else mk c f t
  have hback : ∀ x (h : x ∈ A), back x = e.symm ⟨x, h⟩ := fun x h => dif_pos h
  have hbackc : ContinuousOn back A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun x => (hback x x.2).symm
  let W : Set E := interior A ∩ back ⁻¹' triangleStar c f
  have hW : IsOpen W := (hbackc.mono interior_subset).isOpen_inter_preimage isOpen_interior
    (isOpen_triangleStar f)
  let G : E → ℝ × ℝ × ℝ := fun x =>
    (coordinate 0 (back x), coordinate 1 (back x), coordinate 3 (back x))
  have hGc : ContinuousOn G W := by
    have h := hbackc.mono (inter_subset_left.trans interior_subset : W ⊆ A)
    exact ((continuous_coordinate 0).comp_continuousOn h).prodMk
      (((continuous_coordinate 1).comp_continuousOn h).prodMk
        ((continuous_coordinate 3).comp_continuousOn h))
  have hrep : ∀ x ∈ W, ∃ s : stdSimplex ℝ (Fin 4), back x = mk c (c 3 f) s := fun x hx => by
    obtain ⟨g, s, hs⟩ := exists_mk_eq c (back x)
    have hmem : mk c g s ∈ triangleStar c f := hs ▸ hx.2
    obtain ⟨rfl | rfl, -⟩ := (mk_mem_triangleStar_iff h3 f g s).1 hmem
    · have hk : mk c g s ∈ keptPart c O := by
        rw [hs, hback x (interior_subset hx.1)]
        exact (e.symm _).2
      refine ⟨s, hs.symm.trans ((mk_eq_iff c _ _ _ _).2 ⟨rfl, ?_⟩)⟩
      exact changeSetoid_change c ((mk_mem_keptPart_iff hO g s).1 hk hf) g
    · exact ⟨s, hs.symm⟩
  have hGi : InjOn G W := fun x hx x' hx' h => by
    obtain ⟨s, hs⟩ := hrep x hx
    obtain ⟨s', hs'⟩ := hrep x' hx'
    simp only [G, hs, hs', coordinate_mk, Prod.mk.injEq] at h
    have hss : s = s' := by
      have hsum := s.2.2
      have hsum' := s'.2.2
      rw [Fin.sum_univ_four] at hsum hsum'
      refine Subtype.ext (funext fun i => ?_)
      fin_cases i
      · exact h.1
      · exact h.2.1
      · change s.1 2 = s'.1 2
        change s.1 0 + s.1 1 + s.1 2 + s.1 3 = 1 at hsum
        change s'.1 0 + s'.1 1 + s'.1 2 + s'.1 3 = 1 at hsum'
        linarith [h.1, h.2.1, h.2.2]
      · exact h.2.2
    have hxx : e.symm ⟨x, interior_subset hx.1⟩ = e.symm ⟨x', interior_subset hx'.1⟩ :=
      Subtype.ext (by rw [← hback, ← hback, hs, hs', hss])
    exact congrArg Subtype.val (e.symm.injective hxx)
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (show Module.finrank ℝ E = Module.finrank ℝ (ℝ × ℝ × ℝ) by simp [hE]) hW hGc hGi
  have hbacky : back (e ⟨mk c f t, hy⟩) = mk c f t := by
    rw [hback _ (e _).2]
    simp
  have hmem : ((t.1 0, t.1 1, 0) : ℝ × ℝ × ℝ) ∈ G '' W := by
    refine ⟨e ⟨mk c f t, hy⟩, ⟨hint, ?_⟩, ?_⟩
    · rw [mem_preimage, hbacky]
      exact (mk_mem_triangleStar_iff h3 f f t).2 ⟨Or.inl rfl, ht0, ht1, ht2⟩
    · simp only [G, hbacky, coordinate_mk, ht3]
  have hline : Continuous fun r : ℝ => ((t.1 0, t.1 1, r) : ℝ × ℝ × ℝ) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hline) 0 hmem
  obtain ⟨x, -, hx⟩ := hball (show -(δ / 2) ∈ Metric.ball (0 : ℝ) δ by
    rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by positivity)]
    linarith)
  have hneg : coordinate 3 (back x) = -(δ / 2) := congrArg (fun p => p.2.2) hx
  obtain ⟨g, s, hs⟩ := exists_mk_eq c (back x)
  rw [← hs, coordinate_mk] at hneg
  have := s.2.1 3
  linarith

include hO h3 hE hA e in
/-- If the domain is the closure of its interior, no triangle has flags that are left out on both
sides. -/
theorem change_three_notMem (hcl : A ⊆ closure (interior A)) {f : Φ} (hf : f ∈ O) :
    c 3 f ∉ O := by
  intro hf'
  let t : stdSimplex ℝ (Fin 4) := coneSimplex
    ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩ 0 (left_mem_Icc.2 zero_le_one)
  have ht3 : t.1 3 = 0 := coneSimplex_last _ _ _
  have ht : ∀ i : Fin 3, 0 < t.1 i.castSucc := fun i => by
    rw [coneSimplex_castSucc]
    norm_num
  have hall : ∀ y : keptPart c O, y.1 ∈ triangleStar c f → (e y : E) ∈ frontier A := by
    rintro ⟨y, hy⟩ hyf
    obtain ⟨g, s, rfl⟩ := exists_mk_eq c y
    obtain ⟨hg, h0, h1, h2⟩ := (mk_mem_triangleStar_iff h3 f g s).1 hyf
    have hgO : g ∈ O := by
      rcases hg with rfl | rfl
      · exact hf
      · exact hf'
    exact apply_mem_frontier hO h3 hE hA e hgO ((mk_mem_keptPart_iff hO g s).1 hy hgO) h0 h1 h2 hy
  have hy : mk c f t ∈ keptPart c O := (mk_mem_keptPart_iff hO f t).2 fun _ => ht3
  have hopen : IsOpen {x : A | (e.symm x).1 ∈ triangleStar c f} :=
    (isOpen_triangleStar f).preimage (continuous_subtype_val.comp e.symm.continuous)
  obtain ⟨W, hW, hWA⟩ := isOpen_induced_iff.1 hopen
  have hmem : e ⟨mk c f t, hy⟩ ∈ Subtype.val ⁻¹' W := by
    rw [hWA]
    change (e.symm (e _)).1 ∈ triangleStar c f
    rw [e.symm_apply_apply]
    exact (mk_mem_triangleStar_iff h3 f f t).2 ⟨Or.inl rfl, ht 0, ht 1, ht 2⟩
  obtain ⟨x, hxW, hx⟩ := mem_closure_iff.1 (hcl (e ⟨mk c f t, hy⟩).2) W hW hmem
  have hx' : (⟨x, interior_subset hx⟩ : A) ∈ {x : A | (e.symm x).1 ∈ triangleStar c f} := by
    rw [← hWA]
    exact hxW
  have := hall _ hx'
  rw [e.apply_symm_apply] at this
  exact this.2 hx

end Domain

/-- The points inside the triangles are dense. -/
theorem dense_coordinate_pos {Ψ : Type*} (d : Fin 3 → Ψ → Ψ) :
    Dense {z : Space d | ∀ i, 0 < coordinate i z} := by
  intro z
  obtain ⟨f, u, rfl⟩ := exists_mk_eq d z
  let γ : Icc (0 : ℝ) 1 → stdSimplex ℝ (Fin 3) := fun r =>
    ⟨(1 - r.1) • u.1 + r.1 • fun _ => 1 / 3, convex_stdSimplex ℝ (Fin 3) u.2
      ⟨fun _ => by norm_num, by simp⟩ (sub_nonneg.2 r.2.2) r.2.1 (by ring)⟩
  have hγ : Continuous fun r => mk d f (γ r) := by
    refine (continuous_mk d f).comp (Continuous.subtype_mk ?_ _)
    exact (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const))
  have h0 : mk d f (γ ⟨0, left_mem_Icc.2 zero_le_one⟩) = mk d f u := by
    refine congrArg (mk d f) (Subtype.ext ?_)
    simp [γ]
  rw [← h0]
  refine map_mem_closure (f := fun r => mk d f (γ r)) hγ
    (show (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ closure (Subtype.val ⁻¹' Ioi 0)
      from ?_) fun r hr i => ?_
  · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    simp only [mem_preimage, Subtype.image_preimage_coe]
    rw [show Icc (0 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 from
      ext fun x => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩,
      closure_Ioc (by norm_num)]
    exact left_mem_Icc.2 zero_le_one
  · rw [coordinate_mk]
    change 0 < (1 - r.1) * u.1 i + r.1 * (1 / 3)
    have h1 := mul_nonneg (sub_nonneg.2 r.2.2) (u.2.1 i)
    have h2 : 0 < r.1 := hr
    linarith

section LinkBase

variable (K : Quotient (changeSetoid c {i | i ≠ 3}))

/-- The triangles round the last vertex of a class of tetrahedra, in the glued space. -/
def linkBase : Link c K → Space c :=
  Quot.lift (fun a => mk c a.1.1 (coneSimplex a.2 0 (left_mem_Icc.2 zero_le_one))) <| by
    rintro ⟨f, u⟩ ⟨g, u'⟩ ⟨i, rfl, rfl, hi⟩
    refine Quot.sound ⟨i.castSucc, rfl, rfl, ?_⟩
    change (coneSimplex u 0 (left_mem_Icc.2 zero_le_one)).1 i.castSucc = 0
    rw [coneSimplex_castSucc, show u.1 i = 0 from hi, mul_zero]

/-- The value at a point of a triangle. -/
theorem linkBase_mk (f : ClassFlag c {i | i ≠ 3} K) (u : stdSimplex ℝ (Fin 3)) :
    linkBase K (mk _ f u) = mk c f.1 (coneSimplex u 0 (left_mem_Icc.2 zero_le_one)) :=
  rfl

/-- The triangles lie continuously in the glued space. -/
theorem continuous_linkBase : Continuous (linkBase K) := by
  refine continuous_quot_lift _ (continuous_sigma fun f => (continuous_mk c f.1).comp ?_)
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    exact continuous_const
  · simp only [Fin.snoc_castSucc]
    exact continuous_const.mul (continuous_simplexCoord j)

/-- The triangles are kept. -/
theorem linkBase_mem_keptPart (z : Link c K) : linkBase K z ∈ keptPart c O := by
  obtain ⟨f, u, rfl⟩ := exists_mk_eq _ z
  exact ⟨f.1, _, rfl, fun _ => coneSimplex_last _ _ _⟩

end LinkBase

end FurtherTheorems.WalkerWang
