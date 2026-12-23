/-
Systems of curves round a new hole, cut by cells.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchJoins
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchRetract
import Canon.Lemmas.Skein.StripGraph.CellSubset

/-!
# Systems of curves round a new hole

A system of curves on a banded graph and round a new hole at its rim is cut into arcs by the cells
of the graph and the cells above and below the hole.

## Main definitions and results

* `FurtherTheorems.GraphLikeBasis.IsArchSystem`: systems of curves round the hole, with the pairs of
  points which they join in the cells at the hole.
* `FurtherTheorems.GraphLikeBasis.IsArchSystem.exists_homotopy`: two systems with the same pairs are
  homotopic outside the hole.
-/

open scoped Manifold ContDiff
open Set Metric Function Topology FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE c : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}
  {colour : Fin nE → ℕ} {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}
  {τ : Equiv.Perm (Fin (colour h.1))}
  {δ₀ : Fin (colour h.1) ⊕ Bool × Fin c → Fin (colour h.1) ⊕ Bool × Fin c}
  {δ₁ : Fin c ⊕ Fin c → Fin c ⊕ Fin c} {g : Bool × Fin c → F} {W : Set F}

/-- The cells of the old graph away from the rim. -/
abbrev RestCell (G : Skein.StripGraph F nV nE) (h : Fin nE × Bool) : Type :=
  {a : Fin nV ⊕ Fin nE // a ≠ .inl (G.ends h.1 h.2) ∧ a ≠ .inr h.1}

/-- The cells: that below the hole, that above the hole with the edge at the rim, and the rest. -/
def archCell (G : Skein.StripGraph F nV nE) (h : Fin nE × Bool) (X : ℝ × ℝ → F) :
    Option (Option (RestCell G h)) → Set F
  | none => X '' archLower
  | some none => G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ X '' archUpper
  | some (some a) => closedCell G a

variable (G h) in
/-- The ends of the edge away from the rim, and the gates. -/
def farEnd (τ : Equiv.Perm (Fin (colour h.1))) (g : Bool × Fin c → F) :
    Fin (colour h.1) ⊕ Bool × Fin c → F :=
  Sum.elim (fun k => G.endPoint colour h.1 (!h.2) (τ k)) g

/-- The gates on the right, and those on the left. -/
def gateEnd (g : Bool × Fin c → F) : Fin c ⊕ Fin c → F :=
  Sum.elim (fun i => g (false, i)) fun i => g (true, i)

variable (G h) in
/-- The points in which the curves enter the cells. -/
def archMark (τ : Equiv.Perm (Fin (colour h.1))) (g : Bool × Fin c → F) :
    Option (Option (RestCell G h)) → Set F
  | none => range (gateEnd g)
  | some none => range (farEnd G h τ g)
  | some (some a) => cellMarks G colour a

variable (G h X D τ δ₀ δ₁ g W) in
/-- The set `W` is a **system of curves round the hole**: on the old graph it is a tangle state for
the diagrams `D` with another one at the rim, and near the hole it joins the points as the maps
say. -/
structure IsArchSystem : Prop where
  isCompact : IsCompact W
  subset : W ⊆ G.pointSurface ∪ X '' (archUpper ∪ archLower)
  isTangleState : ∃ E, G.IsTangleState colour (update D h.1 E) (W ∩ G.pointSurface)
  injective : Injective g
  gate : W ∩ X '' archUpper ∩ X '' archLower = range g
  upper : JoinsEnds (W ∩ (G.strip h.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∪ X '' archUpper))
    (farEnd G h τ g) δ₀
  lower : JoinsEnds (W ∩ X '' archLower) (gateEnd g) δ₁

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
theorem range_gateEnd : range (gateEnd g) = range g := by
  ext x
  constructor
  · rintro ⟨i | i, rfl⟩
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  · rintro ⟨⟨_ | _, i⟩, rfl⟩
    exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]

theorem range_farEnd : range (farEnd G h τ g) = range (G.endPoint colour h.1 !h.2) ∪ range g := by
  rw [farEnd, Sum.elim_range]
  congr 1
  exact τ.surjective.range_comp (G.endPoint colour h.1 !h.2)

section

variable {f : F → F} {g' : Bool × Fin c → F} (hf : ∀ q, f (g q) = g' q)
include hf

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
theorem apply_gateEnd (i : Fin c ⊕ Fin c) : f (gateEnd g i) = gateEnd g' i := by
  rcases i with i | i <;> exact hf _

theorem apply_farEnd (hfG : ∀ x ∈ G.pointSurface, f x = x) (i : Fin (colour h.1) ⊕ Bool × Fin c) :
    f (farEnd G h τ g i) = farEnd G h τ g' i := by
  rcases i with k | q
  · exact hfG _ (Or.inr (mem_iUnion.2 ⟨h.1, G.endPoint_mem_strip colour h.1 (!h.2) _⟩))
  · exact hf q

end

namespace IsArchSite

variable (hs : IsArchSite G h ρ X)
include hs

theorem closedCell_subset (a : RestCell G h) : closedCell G a ⊆ G.pointSurface := by
  obtain ⟨v | e, ha, -⟩ := a
  · exact hs.disc_subset fun hv => ha (congrArg _ hv)
  · exact fun x hx => Or.inr (mem_iUnion.2 ⟨e, hx⟩)

theorem inter_closedCell (W : Set F) (a : RestCell G h) :
    W ∩ closedCell G a = W ∩ G.pointSurface ∩ closedCell G a := by
  rw [inter_assoc, inter_eq_right.2 (hs.closedCell_subset a)]

theorem inSurface (a : RestCell G h) : InSurface G a := by
  obtain ⟨v | e, ha, -⟩ := a
  · exact fun hv => ha (congrArg _ ((hs.card_eq_one_iff v).1 hv))
  · trivial

/-- Every cell is a closed disc. -/
theorem exists_param_archCell [T2Space F] (k : Option (Option (RestCell G h))) : ∃ φ : ℂ → F,
    ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
      φ '' closedBall 0 1 = archCell G h X k := by
  rcases k with _ | _ | ⟨v | e, -⟩
  · exact hs.isRimChart.exists_param_lower
  · exact hs.exists_param_upper
  · obtain ⟨φ, h1, h2, h3, -⟩ := G.exists_disc_param v
    exact ⟨φ, h1, h2, h3⟩
  · obtain ⟨φ, h1, h2, h3, -⟩ := G.exists_strip_param e
    exact ⟨φ, h1, h2, h3⟩

/-- The cells lie outside the hole. -/
theorem archCell_subset (k : Option (Option (RestCell G h))) :
    archCell G h X k ⊆ {X (3, 0)}ᶜ := by
  have h1 : archStep 3 = 0 := archStep_eq_zero (by norm_num)
  have h2 : X (3, 0) ∉ G.pointSurface := hs.notMem_pointSurface (by norm_num)
  rw [subset_compl_singleton_iff]
  rcases k with _ | _ | a
  · rintro ⟨p, hp, hpX⟩
    rw [hs.isRimChart.injective hpX] at hp
    have h3 := hp.2.2
    norm_num [h1] at h3
  · rintro (h3 | ⟨p, hp, hpX⟩)
    · exact h2 (Or.inr (mem_iUnion.2 ⟨h.1, h3⟩))
    · rw [hs.isRimChart.injective hpX] at hp
      have h3 := hp.2.1
      norm_num [h1] at h3
  · exact fun h3 => h2 (hs.closedCell_subset a h3)

/-- Every point in which the curves enter a cell lies in another cell. -/
theorem exists_other_cell {k : Option (Option (RestCell G h))} {x : F}
    (hx : x ∈ archMark G h τ g k) : ∃ l, l ≠ k ∧ x ∈ archMark G h τ g l := by
  have hv : ∀ {e : Fin nE} {b : Bool}, (e, b) ≠ h → ∃ ha, ∀ k, G.endPoint colour e b k ∈
      archMark G h τ g (some (some ⟨.inl (G.ends e b), ha⟩)) := fun {e b} hb =>
    ⟨⟨fun h' => hb (hs.eq_of_ends_eq (Sum.inl.inj h')), by simp⟩, fun k =>
      ⟨(e, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, k, rfl⟩⟩
  rcases k with _ | _ | ⟨v | e, ha⟩
  · refine ⟨some none, by simp, ?_⟩
    have h1 : x ∈ range g := range_gateEnd (g := g) ▸ hx
    exact (range_farEnd (G := G) (h := h) (τ := τ)).superset (Or.inr h1)
  · rcases (range_farEnd (G := G) (h := h) (τ := τ)).subset hx with ⟨k, rfl⟩ | h1
    · obtain ⟨ha, h1⟩ := hv (e := h.1) (b := !h.2) fun h' => by
        simpa using congrArg Prod.snd h'
      exact ⟨_, by simp, h1 k⟩
    · exact ⟨none, by simp, (range_gateEnd (g := g)).superset h1⟩
  · obtain ⟨⟨e, b⟩, hb, k, rfl⟩ := hx
    obtain rfl := (Finset.mem_filter.1 hb).2
    by_cases he : e = h.1
    · subst he
      have h1 : b = !h.2 := Bool.eq_not_of_ne fun h' => ha.1 (by rw [h'])
      subst h1
      exact ⟨some none, by simp, (range_farEnd (G := G) (h := h) (τ := τ)).superset
        (Or.inl ⟨k, rfl⟩)⟩
    · refine ⟨some (some ⟨.inr e, by simp, fun h' => he (Sum.inr.inj h')⟩), by simp, ?_⟩
      cases b
      exacts [⟨.inl k, rfl⟩, ⟨.inr k, rfl⟩]
  · have he : e ≠ h.1 := fun h' => ha.2 (congrArg _ h')
    rcases hx with ⟨k | k, rfl⟩
    · obtain ⟨ha, h1⟩ := hv (e := e) (b := false) fun h' => he (congrArg Prod.fst h')
      exact ⟨_, by simp, h1 k⟩
    · obtain ⟨ha, h1⟩ := hv (e := e) (b := true) fun h' => he (congrArg Prod.fst h')
      exact ⟨_, by simp, h1 k⟩

end IsArchSite

namespace IsArchSystem

variable (hW : IsArchSystem G h X D τ δ₀ δ₁ g W) (hs : IsArchSite G h ρ X)
include hW hs

/-- The gates lie on the line `y = 1`. -/
theorem notMem_pointSurface (q : Bool × Fin c) : g q ∉ G.pointSurface := by
  obtain ⟨⟨-, p, hp, hpq⟩, p', hp', hpq'⟩ := hW.gate.superset (mem_range_self q)
  have h1 := hs.isRimChart.injective (hpq.trans hpq'.symm)
  subst h1
  rw [← hpq]
  exact hs.notMem_pointSurface ((eq_one_of_mem_archUpper hp hp').2.trans_lt (by norm_num))

theorem injective_farEnd : Injective (farEnd G h τ g) := by
  have h1 : ∀ k, G.endPoint colour h.1 (!h.2) k ∈ G.pointSurface := fun k =>
    Or.inr (mem_iUnion.2 ⟨h.1, G.endPoint_mem_strip colour h.1 (!h.2) k⟩)
  rintro (k | q) (k' | q') hkq
  · exact congrArg _ (τ.injective (Fin.ext ((G.endPoint_eq_iff colour).1 hkq).2))
  · exact (hW.notMem_pointSurface hs q' ((show _ = g q' from hkq) ▸ h1 _)).elim
  · exact (hW.notMem_pointSurface hs q ((show g q = _ from hkq) ▸ h1 _)).elim
  · exact congrArg _ (hW.injective hkq)

omit hs in
theorem injective_gateEnd : Injective (gateEnd g) := by
  rintro (i | i) (j | j) hij <;> have h1 := hW.injective hij <;> simp_all

/-- The cells contain the system. -/
theorem subset_iUnion : W ⊆ ⋃ k, archCell G h X k := by
  intro x hx
  rcases hW.subset hx with (h1 | h1) | ⟨p, hp | hp, rfl⟩
  · obtain ⟨v, hv, h1⟩ := mem_iUnion₂.1 h1
    exact mem_iUnion.2 ⟨some (some ⟨.inl v, fun h' => hv ((hs.card_eq_one_iff v).2
      (Sum.inl.inj h')), by simp⟩), h1⟩
  · obtain ⟨e, h1⟩ := mem_iUnion.1 h1
    by_cases he : e = h.1
    · exact mem_iUnion.2 ⟨some none, Or.inl (he ▸ h1)⟩
    · exact mem_iUnion.2 ⟨some (some ⟨.inr e, by simp, fun h' => he (Sum.inr.inj h')⟩), h1⟩
  · exact mem_iUnion.2 ⟨some none, Or.inr ⟨p, hp, rfl⟩⟩
  · exact mem_iUnion.2 ⟨none, p, hp, rfl⟩

omit hs in
theorem archMark_subset (k : Option (Option (RestCell G h))) :
    archMark G h τ g k ⊆ W ∩ archCell G h X k := by
  obtain ⟨E, hE⟩ := hW.isTangleState
  rcases k with _ | _ | ⟨v | e, ha⟩
  · show range (gateEnd g) ⊆ _
    rw [range_gateEnd, ← hW.gate]
    exact fun x hx => ⟨hx.1.1, hx.2⟩
  · show range (farEnd G h τ g) ⊆ _
    rw [range_farEnd, ← hW.gate]
    refine union_subset ?_ fun x hx => ⟨hx.1.1, Or.inr hx.1.2⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨(endPoint_mem hE _ _ _).1, Or.inl (G.endPoint_mem_strip _ _ _ _)⟩
  · rintro _ ⟨a, ha', k, rfl⟩
    refine ⟨(endPoint_mem hE _ _ _).1, ?_⟩
    show _ ∈ G.disc v
    rw [← (Finset.mem_filter.1 ha').2]
    exact G.strip_end_mem_disc _ _ (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo k))
  · rintro _ ⟨k | k, rfl⟩ <;>
    exact ⟨(endPoint_mem hE _ _ _).1, G.endPoint_mem_strip _ _ _ _⟩

/-- Two cells share only such points of the system. -/
theorem inter_subset {k l : Option (Option (RestCell G h))} (hkl : k ≠ l) :
    W ∩ archCell G h X k ∩ archCell G h X l ⊆ archMark G h τ g k := by
  obtain ⟨E, hE⟩ := hW.isTangleState
  have hlow : ∀ p ∈ archLower, X p ∉ G.pointSurface := fun p hp =>
    hs.notMem_pointSurface (by linarith [hp.2.2, (archStep_mem p.1).2])
  -- the cells above and below the hole
  have h1 : ∀ x ∈ W, x ∈ archCell G h X none → x ∈ archCell G h X (some none) → x ∈ range g := by
    rintro _ hx ⟨p, hp, rfl⟩ (h2 | h2)
    · exact (hlow p hp (Or.inr (mem_iUnion.2 ⟨h.1, h2⟩))).elim
    · exact hW.gate.subset ⟨⟨hx, h2⟩, p, hp, rfl⟩
  have h2 : ∀ a x, x ∈ archCell G h X none → x ∉ archCell G h X (some (some a)) := by
    rintro a _ ⟨p, hp, rfl⟩ h3
    exact hlow p hp (hs.closedCell_subset a h3)
  -- two cells of the old graph
  have h3 : ∀ a b, a ≠ b → ∀ x ∈ W, x ∈ closedCell G a → x ∈ closedCell G b →
      x ∈ G.pointSurface → x ∈ marks G colour := fun a b hab x hx ha hb hxG => by
    by_contra hxm
    exact hab (cell_unique (isCellSystem_of_isTangleState hE) ⟨hx, hxG⟩ hxm ha hb)
  have h4 : ∀ (a : RestCell G h), ∀ x ∈ W, x ∈ archCell G h X (some none) → x ∈ closedCell G a →
      x ∈ range (G.endPoint colour h.1 !h.2) ∧ x ∈ cellMarks G colour a := by
    intro a x hx h5 h6
    have hup : ∀ p : ℝ × ℝ, p.2 ≤ 4 → X p ∉ closedCell G a := by
      obtain ⟨v | e, ha⟩ := a
      · exact fun p hp => hs.notMem_disc (fun h' => ha.1 (congrArg _ h')) hp
      · exact fun p hp => hs.notMem_strip (fun h' => ha.2 (congrArg _ h')) hp
    have h7 : x ∈ closedCell G (.inr h.1) := by
      refine h5.resolve_right ?_
      rintro ⟨p, hp, rfl⟩
      exact hup p hp.2.2 h6
    have h8 := h3 _ _ (fun h' => a.2.2 h'.symm) x hx h7 h6 (hs.closedCell_subset a h6)
    refine ⟨?_, mem_cellMarks h8 h6⟩
    have h9 : ∀ k, x ≠ G.endPoint colour h.1 h.2 k := by
      rintro k rfl
      obtain ⟨t, -, ht⟩ := hs.exists_strip_eq (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo k))
      rw [Skein.StripGraph.endPoint, ht] at h6
      exact hup (t, 4) le_rfl h6
    obtain ⟨k | k, hk⟩ := mem_cellMarks h8 h7
    · cases hb : h.2
      · exact (h9 k (by rw [hb]; exact hk.symm)).elim
      · exact ⟨k, hk⟩
    · cases hb : h.2
      · exact ⟨k, hk⟩
      · exact (h9 k (by rw [hb]; exact hk.symm)).elim
  rintro x ⟨⟨hx, hk⟩, hl⟩
  rcases k with _ | _ | a <;> rcases l with _ | _ | b
  · exact (hkl rfl).elim
  · exact (range_gateEnd (g := g)).superset (h1 x hx hk hl)
  · exact (h2 b x hk hl).elim
  · exact (range_farEnd (G := G) (h := h) (τ := τ)).superset (Or.inr (h1 x hx hl hk))
  · exact (hkl rfl).elim
  · exact (range_farEnd (G := G) (h := h) (τ := τ)).superset (Or.inl (h4 b x hx hk hl).1)
  · exact (h2 a x hl hk).elim
  · exact (h4 a x hx hl hk).2
  · exact mem_cellMarks (h3 a b (fun h' => hkl (by rw [Subtype.ext h'])) x hx hk hl
      (hs.closedCell_subset a hk)) hk

/-- In each cell the system consists of components with two such points. -/
theorem exists_pair (hδ₀ : ∀ i, δ₀ i ≠ i) (hδ₁ : ∀ i, δ₁ i ≠ i) (k : Option (Option (RestCell G h)))
    {x : F} (hx : x ∈ W ∩ archCell G h X k) : ∃ a b, a ≠ b ∧
      connectedComponentIn (W ∩ archCell G h X k) x ∩ archMark G h τ g k = {a, b} := by
  obtain ⟨E, hE⟩ := hW.isTangleState
  rcases k with _ | _ | a
  · exact hW.lower.exists_pair hW.injective_gateEnd hδ₁ hx
  · exact hW.upper.exists_pair (hW.injective_farEnd hs) hδ₀ hx
  · have h1 := (isCellSystem_of_isTangleState hE).pair a (hs.inSurface a)
    rw [← hs.inter_closedCell] at h1
    exact h1 x hx

/-- **Two systems join these points in the same way.** -/
theorem image_component_eq [T2Space F] {g' : Bool × Fin c → F} {W' : Set F}
    (hW' : IsArchSystem G h X D τ δ₀ δ₁ g' W') (hδ₀ : Involutive δ₀) (hδ₁ : Involutive δ₁)
    {f : F → F} (hf : ∀ q, f (g q) = g' q) (hfG : ∀ x ∈ G.pointSurface, f x = x)
    (k : Option (Option (RestCell G h))) {x : F} (hx : x ∈ archMark G h τ g k) :
    f '' (connectedComponentIn (W ∩ archCell G h X k) x ∩ archMark G h τ g k) =
      connectedComponentIn (W' ∩ archCell G h X k) (f x) ∩ archMark G h τ g' k := by
  obtain ⟨E, hE⟩ := hW.isTangleState
  obtain ⟨E', hE'⟩ := hW'.isTangleState
  rcases k with _ | _ | a
  · obtain ⟨i, rfl⟩ := hx
    have h1 := apply_gateEnd hf
    have h2 : f '' (connectedComponentIn (W ∩ X '' archLower) (gateEnd g i) ∩ range (gateEnd g)) =
        connectedComponentIn (W' ∩ X '' archLower) (gateEnd g' i) ∩ range (gateEnd g') :=
      hW.lower.image_component_eq hW'.lower hW.injective_gateEnd hW'.injective_gateEnd hδ₁ h1
        (hW.archMark_subset none ⟨i, rfl⟩) (hW'.archMark_subset none ⟨i, rfl⟩)
    rw [h1]
    exact h2
  · obtain ⟨i, rfl⟩ := hx
    have h1 := apply_farEnd (G := G) (h := h) (τ := τ) hf hfG
    rw [h1]
    exact hW.upper.image_component_eq hW'.upper (hW.injective_farEnd hs) (hW'.injective_farEnd hs)
      hδ₀ h1 (hW.archMark_subset (some none) ⟨i, rfl⟩) (hW'.archMark_subset (some none) ⟨i, rfl⟩)
  · have h1 : cellMarks G colour a ⊆ G.pointSurface := fun y hy =>
      hs.closedCell_subset a (hW.archMark_subset (some (some a)) hy).2
    have h2 : ∀ S : Set F, f '' (S ∩ cellMarks G colour a) = S ∩ cellMarks G colour a := fun S => by
      rw [image_congr fun y hy => hfG y (h1 hy.2), image_id']
    rw [hfG x (h1 hx)]
    show f '' (_ ∩ cellMarks G colour a) = _ ∩ cellMarks G colour a
    rw [h2]
    show connectedComponentIn (W ∩ closedCell G a) x ∩ _ =
      connectedComponentIn (W' ∩ closedCell G a) x ∩ _
    rw [hs.inter_closedCell W, hs.inter_closedCell W']
    have h3 := isClosed_pointSurface G
    obtain ⟨v | e, ha⟩ := a
    · exact component_inter_vertexPoints_eq hE hE' (hW.isCompact.inter_right h3)
        (hW'.isCompact.inter_right h3) (hs.inSurface ⟨_, ha⟩) hx
    · obtain ⟨i, rfl⟩ := hx
      have he : e ≠ h.1 := fun h' => ha.2 (congrArg _ h')
      have h4 := component_inter_eq_pair hE e i
      have h5 := component_inter_eq_pair hE' e i
      rw [update_of_ne he] at h4 h5
      exact h4.trans h5.symm

/-- **Systems of loops that run round the hole in the same way are homotopic outside it.** -/
theorem exists_homotopy [T2Space F] {g' : Bool × Fin c → F} {W' : Set F}
    (hW' : IsArchSystem G h X D τ δ₀ δ₁ g' W') (hδ₀ : Involutive δ₀) (hδ₀' : ∀ i, δ₀ i ≠ i)
    (hδ₁ : Involutive δ₁) (hδ₁' : ∀ i, δ₁ i ≠ i) {P : Bool × Fin c → ℝ → F}
    (hP : ∀ q, ContinuousOn (P q) (Icc 0 1) ∧
      MapsTo (P q) (Icc 0 1) (X '' archUpper ∩ X '' archLower) ∧ P q 0 = g q ∧ P q 1 = g' q)
    {n n' : ℕ} {γ : Fin n → ℝ → F} {γ' : Fin n' → ℝ → F}
    (hγ : ∀ i, Continuous (γ i)) (hγp : ∀ i, Function.Periodic (γ i) 1)
    (hγi : ∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, t = s + k) (hγW : W = ⋃ i, range (γ i))
    (hγ' : ∀ i, Continuous (γ' i)) (hγp' : ∀ i, Function.Periodic (γ' i) 1)
    (hγi' : ∀ i j s t, γ' i s = γ' j t → i = j ∧ ∃ k : ℤ, t = s + k)
    (hγW' : W' = ⋃ i, range (γ' i)) :
    ∃ φ : ℝ × punctured (X (3, 0)) → punctured (X (3, 0)),
      ContinuousOn φ (Icc 0 1 ×ˢ (Subtype.val ⁻¹' W)) ∧ (∀ x, ↑x ∈ W → φ (0, x) = x) ∧
      InjOn (fun x => φ (1, x)) (Subtype.val ⁻¹' W) ∧
      (fun x => φ (1, x)) '' (Subtype.val ⁻¹' W) = Subtype.val ⁻¹' W' := by
  choose φ hφ hφi hφK using hs.exists_param_archCell
  have hclosed : ∀ k, IsClosed (archCell G h X k) := fun k => by
    rw [← hφK k]
    exact ((isCompact_closedBall _ _).image_of_continuousOn (hφ k)).isClosed
  let π : F → ℝ → F := extend g P fun x _ => x
  have hπg : ∀ q, π (g q) = P q := fun q => hW.injective.extend_apply _ _ q
  have hπG : ∀ x ∈ G.pointSurface, π x = fun _ => x := fun x hx =>
    extend_apply' _ _ _ fun ⟨q, hq⟩ => hW.notMem_pointSurface hs q (hq ▸ hx)
  have hg : ∀ q, π (g q) 1 = g' q := fun q => by rw [hπg, (hP q).2.2.2]
  have hG : ∀ x ∈ G.pointSurface, π x 1 = x := fun x hx => by rw [hπG x hx]
  have hmark : ∀ k, ∀ x ∈ archMark G h τ g k, x ∈ range g ∨ x ∈ G.pointSurface := by
    rintro (_ | _ | a) x hx
    · exact Or.inl (range_gateEnd.subset hx)
    · exact (range_farEnd.subset hx).symm.imp_right fun h1 => by
        obtain ⟨k, rfl⟩ := h1
        exact Or.inr (mem_iUnion.2 ⟨h.1, G.endPoint_mem_strip _ _ _ _⟩)
    · exact Or.inr (hs.closedCell_subset a (hW.archMark_subset (some (some a)) hx).2)
  refine Skein.exists_homotopy_of_cells_subset (K₀ := archCell G h X) (K := archCell G h X)
    (P := archMark G h τ g) (P' := archMark G h τ g') (π := π) (U := punctured (X (3, 0)))
    hγ hγp hγi hγ' hγp' hγi' hγW hγW' hφ hφi hφK hclosed (fun _ => Subset.rfl) (fun k x hx => ?_)
    (fun k => ?_) (fun x hx y hy hxy => ?_) (fun k => ?_) (fun k x hx => hs.exists_other_cell hx)
    (hW.subset_iUnion hs) (hW'.subset_iUnion hs) hW.archMark_subset hW'.archMark_subset
    (fun k l => hW.inter_subset hs) (fun k l => hW'.inter_subset hs)
    (fun k x => hW.exists_pair hs hδ₀' hδ₁' k) (fun k x => hW'.exists_pair hs hδ₀' hδ₁' k)
    (fun k x hx => hW.image_component_eq hs hW' hδ₀ hδ₁ (f := fun x => π x 1) hg hG k hx)
    hs.archCell_subset
  · rcases hmark k x hx with ⟨q, rfl⟩ | h1
    · rw [hπg]
      obtain ⟨h1, h2, h3, -⟩ := hP q
      refine ⟨h1, fun t ht => ?_, h3⟩
      rcases k with _ | _ | a
      · exact (h2 ht).2
      · exact Or.inr (h2 ht).1
      · exact (hW.notMem_pointSurface hs q (hs.closedCell_subset a
          (hW.archMark_subset (some (some a)) hx).2)).elim
    · rw [hπG x h1]
      exact ⟨continuousOn_const, fun _ _ => (hW.archMark_subset k hx).2, rfl⟩
  · rcases k with _ | _ | a
    · exact (range_comp _ _).symm.trans
        (congrArg range (funext (apply_gateEnd (f := fun x => π x 1) hg)))
    · exact (range_comp _ _).symm.trans
        (congrArg range (funext (apply_farEnd (f := fun x => π x 1) hg hG)))
    · exact (image_congr fun x hx => hG x
        (hs.closedCell_subset a (hW.archMark_subset (some (some a)) hx).2)).trans (image_id' _)
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨l, hl⟩ := mem_iUnion.1 hy
    rcases hmark k x hk with ⟨q, rfl⟩ | h1 <;> rcases hmark l y hl with ⟨q', rfl⟩ | h2
    · rw [hW'.injective (((hg q).symm.trans hxy).trans (hg q'))]
    · exact (hW'.notMem_pointSurface hs q (((hg q).symm.trans hxy).trans (hG y h2) ▸ h2)).elim
    · exact (hW'.notMem_pointSurface hs q'
        (((hg q').symm.trans hxy.symm).trans (hG x h1) ▸ h1)).elim
    · exact ((hG x h1).symm.trans hxy).trans (hG y h2)
  · rcases k with _ | _ | a
    · exact finite_range _
    · exact finite_range _
    · exact (finite_marks (G := G) (colour := colour)).subset
        (cellMarks_subset (a : Fin nV ⊕ Fin nE))

end IsArchSystem

end FurtherTheorems.GraphLikeBasis
