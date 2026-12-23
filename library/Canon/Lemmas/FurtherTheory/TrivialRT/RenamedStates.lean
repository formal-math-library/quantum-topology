import Canon.Lemmas.FurtherTheory.TrivialRT.InvariantStates

/-!
# Names of the vertices of a sphere

## Main results

* `DefectTQFT.Ribbonisation.contraction_map`: the value of a complex with two ends does not depend
  on the names of the vertices of its outgoing end.
* `DefectTQFT.PointDefect.state_map`: the states of a point defect do not depend on the names of the
  vertices, so they are invariant under the symmetries of the sphere.
-/

universe u

noncomputable section

namespace DefectTQFT

open StratifiedComplex Ribbonisation Finset FurtherTheory.EulerRT

variable {k : Type u} [Field k]

namespace Ribbonisation

section Map

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {N : StratifiedComplex L c} {g g' σ : ℕ → ℕ}

theorem image_image_of_mem (hg : ∀ v ∈ N.vertices, g' (σ v) = g v) {s : Finset ℕ}
    (hs : s ∈ N.faces) : (s.image σ).image g' = s.image g := by
  rw [image_image]
  exact image_congr fun v hv => hg v (mem_vertices_of_mem hs hv)

/-- The simplices of dimension `m` in strata of one dimension are those of a renamed complex. -/
theorem exists_cell_equiv (hσ : Set.InjOn σ N.vertices) (i : Fin (n + 1)) (m : ℕ) :
    ∃ e : {p : Finset ℕ × L i // N.label p.1 = some ⟨i, p.2⟩ ∧ p.1.card + c = m} ≃
        {p : Finset ℕ × L i // (N.map σ).label p.1 = some ⟨i, p.2⟩ ∧ p.1.card + c = m},
      ∀ s, (e s).1.1 = s.1.1.image σ := by
  have hV (s : {p : Finset ℕ × L i // N.label p.1 = some ⟨i, p.2⟩ ∧ p.1.card + c = m}) :
      s.1.1 ⊆ N.vertexFinset :=
    subset_vertexFinset (mem_faces.2 (Option.isSome_of_eq_some s.2.1))
  have hc {s : Finset ℕ} (hs : s ⊆ N.vertexFinset) : (s.image σ).card = s.card :=
    card_image_of_injOn (hσ.mono fun v hv => mem_vertexFinset.1 (hs hv))
  refine ⟨.ofBijective (fun s => ⟨(s.1.1.image σ, s.1.2), (label_map_image hσ (hV s)).trans s.2.1,
    (congrArg (· + c) (hc (hV s))).trans s.2.2⟩) ⟨fun s t h => ?_, fun t => ?_⟩, fun s => rfl⟩
  · have h₁ : s.1.1.image σ = t.1.1.image σ := congrArg (·.1.1) h
    have h₂ : s.1.2 = t.1.2 := congrArg (·.1.2) h
    refine Subtype.ext (Prod.ext ?_ h₂)
    rw [← filter_image_of_injOn hσ (hV s), ← filter_image_of_injOn hσ (hV t), h₁]
  · obtain ⟨s, hs, h⟩ := exists_of_mem_faces_map (mem_faces.2 (Option.isSome_of_eq_some t.2.1))
    have hs := subset_vertexFinset hs
    refine ⟨⟨(s, t.1.2), ?_, (congrArg (· + c) ((hc hs).symm.trans (congrArg card h))).trans t.2.2⟩,
      Subtype.ext (Prod.ext h rfl)⟩
    rw [← label_map_image hσ hs, h, t.2.1]

end Map

variable {P : Type (u + 1)} {K : StratifiedComplex (trivialRTLabels k P) 0}
  {M N : StratifiedComplex (trivialRTLabels k P) 1} {f g g' σ : ℕ → ℕ}
  {μ : EndFraming M} {ν : EndFraming N} {ν' : EndFraming (N.map σ)}
  {b : EndColouring N} {b' : EndColouring (N.map σ)}

theorem ends_map (hσ : Set.InjOn σ N.vertices) (hg : ∀ v ∈ N.vertices, g' (σ v) = g v) :
    ends M (N.map σ) f g' = ends M N f g := by
  refine congrArg (((·.image f) '' M.faces) ∪ ·) (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
    exact ⟨s, hs, (image_image_of_mem hg hs).symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s.image σ, (mem_faces_map hσ).2 ⟨s, hs, rfl⟩, image_image_of_mem hg hs⟩

/-- The value does not depend on the names of the vertices of the outgoing end. -/
theorem contraction_map (hσ : Set.InjOn σ N.vertices) (hg : ∀ v ∈ N.vertices, g' (σ v) = g v)
    (d : Framing K f g μ ν) (h : AgreeAlong σ ν b ν' b') :
    ∃ d' : Framing K f g' μ ν', ∀ F, value.contraction d' F b' = value.contraction d F b := by
  have hE := ends_map (M := M) (f := f) hσ hg
  have hs (s : SurfaceCell N) : s.cell ∈ N.faces :=
    mem_faces.2 (Option.isSome_of_eq_some s.label_eq)
  have hp (p : LineCell N) : p.cell ∈ N.faces :=
    mem_faces.2 (Option.isSome_of_eq_some p.label_eq)
  obtain ⟨e, he⟩ : ∃ e : SurfaceCell N ≃ SurfaceCell (N.map σ), ∀ s, (e s).cell = s.cell.image σ :=
    exists_cell_equiv hσ 2 3
  obtain ⟨e', he'⟩ : ∃ e : LineCell N ≃ LineCell (N.map σ), ∀ s, (e s).cell = s.cell.image σ :=
    exists_cell_equiv hσ 1 2
  have hes (s : SurfaceCell N) : (e s).cell.image g' = s.cell.image g :=
    (congrArg _ (he s)).trans (image_image_of_mem hg (hs s))
  have hep (p : LineCell N) : (e' p).cell.image g' = p.cell.image g :=
    (congrArg _ (he' p)).trans (image_image_of_mem hg (hp p))
  refine ⟨⟨d.1, d.2.1, fun _ _ _ _ _ _ h₁ h₂ => d.2.2.1 _ _ _ _ _ _ h₁ (hE ▸ h₂), d.2.2.2.1,
    fun ε s t t' p t₀ h₁ h₂ h₃ => ?_, d.2.2.2.2.2⟩, fun F => ?_⟩
  · obtain ⟨p, rfl⟩ := e'.surjective p
    obtain ⟨t₀, ht₀⟩ := t₀
    obtain ⟨t₁, rfl⟩ := e.surjective t₀
    have h₀ : p.cell ⊆ t₁.cell := fun v hv => by
      rw [he, he'] at ht₀
      obtain ⟨w, hw, hwv⟩ := mem_image.1 (ht₀ (mem_image_of_mem σ hv))
      exact hσ (mem_vertices_of_mem (hs _) hw) (mem_vertices_of_mem (hp _) hv) hwv ▸ hw
    exact (d.2.2.2.2.1 ε s t t' p ⟨t₁, h₀⟩ ((hep p).symm.trans h₁) h₂
      ((hes t₁).symm.trans_le h₃)).trans
      ((h.2 p _ (he' p)).2 ⟨t₁, h₀⟩ ⟨e t₁, ht₀⟩ (he t₁)).symm
  · refine Finset.sum_congr rfl fun a _ => congrArg (· * F a) (congrArg₂ (· * ·) ?_ ?_)
    · rw [hE]
    · refine finsum_eq_of_bijective _ (Equiv.subtypeEquivRight fun c => ?_).bijective fun c => ?_
      · refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
          ⟨fun H ε s p hp => ?_, fun H ε s p hp => ?_⟩
        · exact (H ε s (e' p) ((hep p).trans hp)).trans (h.2 p _ (he' p)).1
        · obtain ⟨p, rfl⟩ := e'.surjective p
          exact (H ε s p ((hep p).symm.trans hp)).trans (h.2 p _ (he' p)).1.symm
      · refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) ?_) rfl
        · rw [hE]
          rfl
        · refine finprod_eq_of_bijective _ ((e.symm.prodCongr (.refl _)).subtypeEquiv
            fun q => ?_).bijective fun q => ?_
          · rw [← hes, Equiv.prodCongr_apply, Prod.map_fst, e.apply_symm_apply]
            rfl
          · obtain ⟨⟨s, q⟩, hq⟩ := q
            obtain ⟨s, rfl⟩ := e.surjective s
            exact congrArg (fun i : ℕ => q.1.label.coord i (q.1.label.copairingVec (c.1.1 q)))
              ((h.1 s _ (he s)).trans (congrArg (fun s => (b.1 s : ℕ)) (e.symm_apply_apply s).symm))

end Ribbonisation

/-- The states of a point defect do not depend on the names of the vertices. -/
theorem PointDefect.state_map (x : PointDefect k) {S T : DefectObj (eulerRTData k)} {σ : ℕ → ℕ}
    (hσ : Set.InjOn σ S.complex.vertices) (hST : T.complex = S.complex.map σ) (hT hS) {μ a ν b}
    (h : Ribbonisation.AgreeAlong σ μ a ν b) : x.state T hT ν b = x.state S hS μ a := by
  obtain ⟨T, hT'⟩ := T
  obtain rfl : T = S.complex.map σ := hST
  obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder S) μ μ
  obtain ⟨d', hd'⟩ := contraction_map
    (g' := fun w => 3 * Function.invFunOn σ S.complex.vertices w + 2) hσ
    (fun v hv => congrArg (3 * · + 2) (hσ.leftInvOn_invFunOn hv)) d h
  obtain ⟨e, he⟩ := exists_iso_map S.complex hσ
  have hW : IsShell (DefectBordism.renumber (N := ⟨S.complex.map σ, hT'⟩) σ hσ rfl) :=
    isShell_iff.2 ⟨e, FurtherTheory.PointDefects.renameHom_eq_isoHom hσ rfl he⟩
  have h₁ := congrFun (x.value_state hS hT _ d' hW) b
  have h₂ := congrFun (x.value_state hS hS _ d (isShell_cylinder S)) a
  have h₃ := hd' (x.state S hS μ)
  exact h₁.symm.trans (h₃.trans h₂)

end DefectTQFT
