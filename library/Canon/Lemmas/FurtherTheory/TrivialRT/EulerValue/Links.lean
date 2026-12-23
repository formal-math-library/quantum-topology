import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Exponents

/-!
# The edges of surfaces

In a decorated bordism an edge of a surface lies in two triangles of it or in an end.

## Main definitions

* `FurtherTheory.EulerRT.Link W`: the edges of surfaces, with the triangles at them.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.GraphChoices

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

section Facets

variable {P : Type (u + 1)} {K : StratifiedComplex (trivialRTLabels k P) 0} {E : Set (Finset ℕ)}
  (hK : K.HasFacets E) {e : Finset ℕ} (he : e.card = 2) {σ : SurfaceLabel k}
  (hσ : K.label e = some ⟨2, σ⟩)

include hK he hσ

/-- A triangle at an edge of a surface lies in that surface. -/
theorem exists_isCoface {t : SurfaceCell K} (ht : e ⊆ t.cell) :
    t.label = σ ∧ ∃ a, t.cell = insert a e ∧ K.IsCoface e a := by
  have hl : t.label = σ := by
    rcases hK.frontier t.label_eq ht hσ with h | h
    · exact (eq_of_heq (Sigma.ext_iff.1 h).2).symm
    · exact absurd h (lt_irrefl _)
  obtain ⟨a, ha⟩ : ∃ a, t.cell \ e = {a} := card_eq_one.1 (by
    rw [card_sdiff_of_subset ht, he, show t.cell.card = 3 from t.card_eq])
  have hins : t.cell = insert a e := by rw [insert_eq, ← ha, sdiff_union_of_subset ht]
  refine ⟨hl, a, hins, (mem_sdiff.1 (ha ▸ mem_singleton_self a)).2, ?_⟩
  rw [← hins, t.label_eq, hσ, hl]

omit hK in
/-- The triangle of a coface. -/
theorem exists_surfaceCell {a : ℕ} (ha : K.IsCoface e a) :
    ∃ t : SurfaceCell K, t.cell = insert a e :=
  ⟨.mk (insert a e) σ (ha.2.trans hσ) (by rw [card_insert_of_notMem ha.1, he]), rfl⟩

/-- At an end there is one triangle at an edge of a surface. -/
theorem existsUnique_of_mem (h : e ∈ E) : ∃! t : SurfaceCell K, e ⊆ t.cell := by
  obtain ⟨a, ha⟩ := hK.exists_one e h _ hσ (by simp [he])
  obtain ⟨t, ht⟩ := exists_surfaceCell he hσ ((ha a).2 rfl)
  refine ⟨t, (subset_insert a e).trans_eq ht.symm, fun t' ht' => SurfaceCell.ext_cell ?_⟩
  obtain ⟨-, b, hb, hcb⟩ := exists_isCoface hK he hσ ht'
  rw [hb, ht, (ha b).1 hcb]

/-- Off the ends there are two triangles at an edge of a surface. -/
theorem exists_ne_of_notMem (h : e ∉ E) : ∃ t t' : SurfaceCell K, t ≠ t' ∧ e ⊆ t.cell ∧
    e ⊆ t'.cell ∧ ∀ s : SurfaceCell K, e ⊆ s.cell → s = t ∨ s = t' := by
  obtain ⟨a, b, hab, hco, -⟩ := hK.exists_two e h _ hσ (by simp [he])
  obtain ⟨t, ht⟩ := exists_surfaceCell he hσ ((hco a).2 (.inl rfl))
  obtain ⟨t', ht'⟩ := exists_surfaceCell he hσ ((hco b).2 (.inr rfl))
  refine ⟨t, t', fun htt => ?_, (subset_insert a e).trans_eq ht.symm,
    (subset_insert b e).trans_eq ht'.symm, fun s hs => ?_⟩
  · have h' : insert a e = insert b e := by rw [← ht, ← ht', htt]
    have ha := h' ▸ mem_insert_self a e
    exact (mem_insert.1 ha).elim hab ((hco a).2 (.inl rfl)).1
  · obtain ⟨-, c, hc, hcc⟩ := exists_isCoface hK he hσ hs
    exact ((hco c).1 hcc).imp (fun h => SurfaceCell.ext_cell (by rw [hc, ht, h]))
      fun h => SurfaceCell.ext_cell (by rw [hc, ht', h])

end Facets

variable {M N : DefectObj (trivialRTData k)} (W : Prebordism M N)

/-- The edges of surfaces, with the triangles at them: those inside a surface and those in the two
ends. -/
abbrev Link : Type (u + 1) :=
  SameStrata.EdgePair W.complex ⊕
    {q : SurfaceCell M.complex × SurfaceCell W.complex // q.1.cell.image W.inMap ⊆ q.2.cell} ⊕
      {q : SurfaceCell N.complex × SurfaceCell W.complex // q.1.cell.image W.outMap ⊆ q.2.cell}

variable {W}

/-- The edge. -/
def Link.edge : Link W → Finset ℕ
  | .inl q => q.1.2.2
  | .inr (.inl q) => q.1.1.cell.image W.inMap
  | .inr (.inr q) => q.1.1.cell.image W.outMap

/-- A triangle at the edge. -/
def Link.triangle : Link W → SurfaceCell W.complex
  | .inl q => q.1.1
  | .inr (.inl q) => q.1.2
  | .inr (.inr q) => q.1.2

variable (hW : W.IsDecorated)

include hW in
theorem Link.spec (l : Link W) :
    l.edge ⊆ l.triangle.cell ∧ l.edge.card = 2 ∧ ∃ σ, W.complex.label l.edge = some ⟨2, σ⟩ := by
  have hend : ∀ {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ}, Set.InjOn f O.complex.vertices →
      (∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s) →
      ∀ s : SurfaceCell O.complex, (s.cell.image f).card = 2 ∧
        ∃ σ, W.complex.label (s.cell.image f) = some ⟨2, σ⟩ := fun hf hl s => by
    refine ⟨?_, s.label, (hl _ s.mem_faces).trans s.label_eq⟩
    rw [card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem s.mem_faces hv)]
    exact Nat.add_right_cancel s.card_eq
  rcases l with q | q | q
  · exact ⟨q.2.2.1, q.2.1, q.2.2.2.2.1⟩
  · exact ⟨q.2, hend hW.injOn_in hW.label_in q.1.1⟩
  · exact ⟨q.2, hend hW.injOn_out hW.label_out q.1.1⟩

include hW in
/-- An edge of a surface lies in the ends iff it is not that of two triangles. -/
theorem Link.edge_mem_ends_iff (l : Link W) :
    l.edge ∈ (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces ↔
      l.isRight := by
  obtain ⟨-, hc, σ, hσ⟩ := l.spec hW
  rcases l with q | q | q
  · refine iff_of_false (fun h => ?_) (by simp)
    have hlt := q.2.2.2.2.2
    rw [(existsUnique_of_mem hW.hasFacets hc hσ h).unique q.2.2.1 q.2.2.2.1] at hlt
    exact lt_irrefl _ hlt
  · exact iff_of_true (.inl ⟨_, q.1.1.mem_faces, rfl⟩) rfl
  · exact iff_of_true (.inr ⟨_, q.1.1.mem_faces, rfl⟩) rfl

include hW in
theorem Link.edge_injective : Function.Injective (Link.edge (W := W)) := by
  have hinj : ∀ {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ}, Set.InjOn f O.complex.vertices →
      ∀ {s s' : SurfaceCell O.complex}, s.cell.image f = s'.cell.image f → s = s' :=
    fun {O f} hf {s s'} h => SurfaceCell.ext_cell (by
      have hs : ∀ s : SurfaceCell O.complex, (s.cell : Set ℕ) ⊆ O.complex.vertices := fun s v hv =>
        mem_vertices_of_mem s.mem_faces hv
      exact_mod_cast hf.image_eq_image_iff (hs s) (hs s') |>.1 (by exact_mod_cast h))
  have hdisj : ∀ (s : SurfaceCell M.complex) (s' : SurfaceCell N.complex),
      s.cell.image W.inMap ≠ s'.cell.image W.outMap := fun s s' h => by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces s.mem_faces
    obtain ⟨v', hv', hvv⟩ := mem_image.1 (h ▸ mem_image_of_mem W.inMap hv)
    exact Set.disjoint_left.1 hW.disjoint_ends
      ⟨v, mem_vertices_of_mem s.mem_faces hv, rfl⟩ ⟨v', mem_vertices_of_mem s'.mem_faces hv', hvv⟩
  intro l l' h
  have hr := (l.edge_mem_ends_iff hW).symm.trans ((by rw [h] : _ ↔ _).trans
    (l'.edge_mem_ends_iff hW))
  obtain ⟨-, hc, σ, hσ⟩ := l.spec hW
  rcases l with ⟨⟨t, t', e⟩, he, ht, ht', hs, hlt⟩ | ⟨⟨s, t⟩, ht⟩ | ⟨⟨s, t⟩, ht⟩ <;>
    rcases l' with ⟨⟨u, u', e'⟩, he', hu, hu', hs', hlt'⟩ | ⟨⟨s', t'⟩, ht'⟩ | ⟨⟨s', t'⟩, ht'⟩
  · obtain rfl : e = e' := h
    obtain ⟨x, y, -, -, -, hxy⟩ := exists_ne_of_notMem hW.hasFacets hc hσ
      fun h => by simpa using (Link.edge_mem_ends_iff hW _).1 h
    dsimp only at hlt hlt'
    rcases hxy t ht with h₁ | h₁ <;> rcases hxy t' ht' with h₂ | h₂ <;>
      rcases hxy u hu with h₃ | h₃ <;> rcases hxy u' hu' with h₄ | h₄ <;>
      subst h₁ h₂ h₃ h₄ <;>
      first
        | rfl
        | exact absurd hlt (lt_irrefl _)
        | exact absurd hlt' (lt_irrefl _)
        | exact absurd hlt hlt'.asymm
  · simp at hr
  · simp at hr
  · simp at hr
  · obtain rfl := hinj hW.injOn_in h
    obtain rfl := (existsUnique_of_mem hW.hasFacets hc hσ
      (Or.inl ⟨_, s.mem_faces, rfl⟩)).unique ht ht'
    rfl
  · exact absurd h (hdisj s s')
  · simp at hr
  · exact absurd h.symm (hdisj s' s)
  · obtain rfl := hinj hW.injOn_out h
    obtain rfl := (existsUnique_of_mem hW.hasFacets hc hσ
      (Or.inr ⟨_, s.mem_faces, rfl⟩)).unique ht ht'
    rfl

include hW in
/-- Every edge of a surface occurs. -/
theorem Link.exists_edge_eq {e : Finset ℕ} (he : e.card = 2) {σ : SurfaceLabel k}
    (hσ : W.complex.label e = some ⟨2, σ⟩) : ∃ l : Link W, l.edge = e := by
  have hend : ∀ {O : DefectObj (trivialRTData k)} {f : ℕ → ℕ}, Set.InjOn f O.complex.vertices →
      (∀ s ∈ O.complex.faces, W.complex.label (s.image f) = O.complex.label s) →
      e ∈ (·.image f) '' O.complex.faces → ∃ s : SurfaceCell O.complex, s.cell.image f = e := by
    rintro O f hf hl ⟨s, hs, rfl⟩
    refine ⟨.mk s σ ((hl s hs).symm.trans hσ) ?_, rfl⟩
    rw [← card_image_of_injOn (hf.mono fun v hv => mem_vertices_of_mem hs hv), he]
  by_cases h : e ∈ (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces
  · obtain ⟨t, ht, -⟩ := existsUnique_of_mem hW.hasFacets he hσ h
    rcases h with h | h
    · obtain ⟨s, rfl⟩ := hend hW.injOn_in hW.label_in h
      exact ⟨.inr (.inl ⟨(s, t), ht⟩), rfl⟩
    · obtain ⟨s, rfl⟩ := hend hW.injOn_out hW.label_out h
      exact ⟨.inr (.inr ⟨(s, t), ht⟩), rfl⟩
  · obtain ⟨t, t', hne, ht, ht', -⟩ := exists_ne_of_notMem hW.hasFacets he hσ h
    rcases lt_trichotomy ((t.cell \ e).sum id) ((t'.cell \ e).sum id) with h | h | h
    · exact ⟨.inl ⟨(t, t', e), he, ht, ht', ⟨σ, hσ⟩, h⟩, rfl⟩
    · exact absurd (SameStrata.cell_eq_of_sum_sdiff_eq he ht ht' h) hne
    · exact ⟨.inl ⟨(t', t, e), he, ht', ht, ⟨σ, hσ⟩, h⟩, rfl⟩

/-- The strand of the triangle across the edge. -/
def Link.strand (l : Link W) : Flag W.complex :=
  ⟨l.triangle, l.edge, (l.spec hW).1, (l.spec hW).2.1⟩

variable (cin : ObjectColouring M.complex) (cout : ObjectColouring N.complex)

/-- The tensor at an edge of a surface with the power `m` of the insertion: the copairing inside
the surface and at the outgoing end, the identity at the incoming end. -/
def Link.entry (m : ℤ) (a : ∀ f : Flag W.complex, Fin f.1.label.rank) : Link W → k
  | .inl q => q.1.1.label.coord (flagIndex a q.1.2.1 q.1.2.2)
      (eulerPow q.1.1.label m * q.1.1.label.copairingVec (flagIndex a q.1.1 q.1.2.2))
  | .inr (.inl q) => q.1.2.label.coord (flagIndex a q.1.2 (q.1.1.cell.image W.inMap))
      (eulerPow q.1.2.label m * q.1.2.label.vec (cin.1 q.1.1))
  | .inr (.inr q) => q.1.2.label.coord (cout.1 q.1.1) (eulerPow q.1.2.label m *
      q.1.2.label.copairingVec (flagIndex a q.1.2 (q.1.1.cell.image W.outMap)))

open Classical in
/-- The tensor at another edge does not see the index on a strand. -/
theorem Link.entry_update {l : Link W} {f : Flag W.complex} (h : l.edge ≠ f.2.1) (m : ℤ)
    (a : ∀ f : Flag W.complex, Fin f.1.label.rank) (y : Fin f.1.label.rank) :
    Link.entry cin cout m (Function.update a f y) l = Link.entry cin cout m a l := by
  have hf : ∀ t, flagIndex (Function.update a f y) t l.edge = flagIndex a t l.edge := fun t =>
    flagIndex_update_of_ne a y fun _ => h
  rcases l with q | q | q
  · exact congrArg₂ (fun i j => q.1.1.label.coord i (eulerPow q.1.1.label m *
      q.1.1.label.copairingVec j)) (hf _) (hf _)
  · exact congrArg (fun i => q.1.2.label.coord i (eulerPow q.1.2.label m *
      q.1.2.label.vec (cin.1 q.1.1))) (hf _)
  · exact congrArg (fun i => q.1.2.label.coord (cout.1 q.1.1) (eulerPow q.1.2.label m *
      q.1.2.label.copairingVec i)) (hf _)

/-- A linear form from its values on the basis. -/
theorem sum_apply_vec_mul_coord (A : SurfaceAlgebra k) (φ : A.carrier →ₗ[k] k) (x : A.carrier) :
    ∑ y : Fin A.rank, φ (A.vec y) * A.coord y x = φ x := by
  conv_rhs => rw [← A.sum_coord_smul_vec x,
    ← Fin.sum_univ_eq_sum_range fun y => A.coord y x • A.vec y, map_sum]
  exact sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- A power of the insertion passes through the coordinates. -/
theorem sum_mul_coord (σ : SurfaceLabel k) (φ : σ.carrier →ₗ[k] k) (m : ℤ) (x : σ.carrier) :
    ∑ y : Fin σ.rank, φ (σ.vec y) * σ.coord y (eulerPow σ m * x) =
      ∑ y : Fin σ.rank, φ (eulerPow σ m * σ.vec y) * σ.coord y (eulerPow σ 0 * x) := by
  rw [show eulerPow σ 0 = 1 from by rw [eulerPow, zpow_zero]; rfl, one_mul]
  exact (sum_apply_vec_mul_coord σ.toSurfaceAlgebra φ _).trans
    (sum_apply_vec_mul_coord σ.toSurfaceAlgebra (φ ∘ₗ LinearMap.mulLeft k (eulerPow σ m)) x).symm

/-- A power of the insertion passes through the copairing. -/
theorem sum_mul_copairing (σ : SurfaceLabel k) (φ β : σ.carrier →ₗ[k] k) (m : ℤ) :
    ∑ y : Fin σ.rank, φ (σ.vec y) * β (eulerPow σ m * σ.copairingVec y) =
      ∑ y : Fin σ.rank, φ (eulerPow σ m * σ.vec y) * β (eulerPow σ 0 * σ.copairingVec y) := by
  have h := σ.toSurfaceAlgebra.lift_copairing_mul_comm φ β (SameStrata.eulerPow_comm σ m) 1
  simp only [one_mul] at h
  rw [show eulerPow σ 0 = 1 from by rw [eulerPow, zpow_zero]; rfl]
  simp only [one_mul]
  rw [Fin.sum_univ_eq_sum_range fun y => φ (σ.vec y) * β (eulerPow σ m * σ.copairingVec y),
    Fin.sum_univ_eq_sum_range fun y => φ (eulerPow σ m * σ.vec y) * β (σ.copairingVec y)]
  exact h.symm

open Classical in
/-- A power of the insertion moves from an edge to its triangle. -/
theorem Link.sum_mul_entry (l : Link W) (m : ℤ) (a : ∀ f : Flag W.complex, Fin f.1.label.rank)
    (φ : (l.strand hW).1.label.carrier →ₗ[k] k) :
    ∑ y : Fin (l.strand hW).1.label.rank, φ ((l.strand hW).1.label.vec y) *
        Link.entry cin cout m (Function.update a (l.strand hW) y) l =
      ∑ y : Fin (l.strand hW).1.label.rank,
        φ (eulerPow (l.strand hW).1.label m * (l.strand hW).1.label.vec y) *
          Link.entry cin cout 0 (Function.update a (l.strand hW) y) l := by
  have hself : ∀ y, flagIndex (Function.update a (l.strand hW) y) l.triangle l.edge = y :=
    flagIndex_update_self a (l.strand hW)
  rcases l with q | q | q
  · have hne : q.1.2.1 ≠ q.1.1 := fun h => by
      have := q.2.2.2.2.2
      rw [h] at this
      exact lt_irrefl _ this
    have hother : ∀ y, flagIndex (Function.update a (Link.strand hW (.inl q)) y) q.1.2.1 q.1.2.2 =
        flagIndex a q.1.2.1 q.1.2.2 := fun y =>
      flagIndex_update_of_ne a (f := Link.strand hW (.inl q)) y fun h => absurd h hne
    have he : ∀ m y, Link.entry cin cout m
        (Function.update a (Link.strand hW (.inl q)) y) (.inl q) =
        q.1.1.label.coord (flagIndex a q.1.2.1 q.1.2.2)
          (eulerPow q.1.1.label m * q.1.1.label.copairingVec y) := fun m y =>
      congrArg₂ (fun i j => q.1.1.label.coord i (eulerPow q.1.1.label m *
        q.1.1.label.copairingVec j)) (hother y) (hself y)
    simp only [he]
    exact sum_mul_copairing q.1.1.label φ _ m
  · have he : ∀ m y, Link.entry cin cout m
        (Function.update a (Link.strand hW (.inr (.inl q))) y) (.inr (.inl q)) =
        q.1.2.label.coord y (eulerPow q.1.2.label m * q.1.2.label.vec (cin.1 q.1.1)) := fun m y =>
      congrArg (fun i => q.1.2.label.coord i (eulerPow q.1.2.label m *
        q.1.2.label.vec (cin.1 q.1.1))) (hself y)
    simp only [he]
    exact sum_mul_coord q.1.2.label φ m _
  · have he : ∀ m y, Link.entry cin cout m
        (Function.update a (Link.strand hW (.inr (.inr q))) y) (.inr (.inr q)) =
        q.1.2.label.coord (cout.1 q.1.1)
          (eulerPow q.1.2.label m * q.1.2.label.copairingVec y) := fun m y =>
      congrArg (fun i => q.1.2.label.coord (cout.1 q.1.1) (eulerPow q.1.2.label m *
        q.1.2.label.copairingVec i)) (hself y)
    simp only [he]
    exact sum_mul_copairing q.1.2.label φ _ m

end FurtherTheory.EulerRT
