/-
Renaming the vertices, the slots and the tails of a diagram on a knot.
-/
import Canon.Jacobi.KnotSeries
import Canon.Lemmas.Jacobi.Connected
import Canon.Lemmas.Jacobi.Convergence.Chart
import Canon.Lemmas.Jacobi.Invariance.PairForm
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Renaming the vertices, the slots and the tails

The configuration space integral does not depend on the directions of the edges and follows a
renaming of the vertices and of the legs that keeps their cyclic order, and so does the class of
the diagram.  A reversed vertex changes the sign of both, so that their product does not change.

## Main results

* `Jacobi.Invariance.directionFormValue_tails`, `Jacobi.Invariance.directionFormValue_map`.
* `Jacobi.Invariance.knotConfigurationIntegral_eq`.
* `Jacobi.Invariance.closedClass_rename`.
* `Jacobi.Invariance.knotConfigurationIntegral_smul_closedClass_reverseVertex`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory

noncomputable section

namespace Jacobi.Invariance

open Diagram TangleDiagram
open Convergence (Config)

variable {t s t' s' : ℕ}

/-- Of the two halves of every edge one is the tail chosen for the integral. -/
theorem isEdgeDirection_edgeTails (D : Diagram (Fin t) (Fin s)) :
    D.IsEdgeDirection D.edgeTails := by
  intro h
  have hne : halfEdgeIndex (D.pair h) ≠ halfEdgeIndex h :=
    fun e => D.pair_ne h (halfEdgeIndex.injective e)
  simp only [edgeTails, Finset.mem_filter, Finset.mem_univ, true_and, D.pair_pair, not_lt]
  exact ⟨fun l => l.le, fun l => lt_of_le_of_ne l fun e => hne e.symm⟩

/-- Two choices of tails are equally many. -/
theorem card_edgeDirection {D : Diagram (Fin t) (Fin s)}
    {T T' : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (hT' : D.IsEdgeDirection T') : T.card = T'.card := by
  refine Finset.card_nbij' (fun h => if h ∈ T' then h else D.pair h)
    (fun h => if h ∈ T then h else D.pair h) ?_ ?_ ?_ ?_
  · intro h _
    simp only [Finset.mem_coe]
    split_ifs with h'
    · exact h'
    · exact (hT' _).2 (by rwa [D.pair_pair])
  · intro h _
    simp only [Finset.mem_coe]
    split_ifs with h'
    · exact h'
    · exact (hT _).2 (by rwa [D.pair_pair])
  · intro h hh
    by_cases h' : h ∈ T'
    · simp [h', Finset.mem_coe.1 hh]
    · simp [h', (hT h).1 (Finset.mem_coe.1 hh)]
  · intro h hh
    by_cases h' : h ∈ T
    · simp [h', Finset.mem_coe.1 hh]
    · simp [h', (hT' h).1 (Finset.mem_coe.1 hh)]

/-- The value of the direction forms does not depend on the choice of tails. -/
theorem directionFormValue_tails (D : Diagram (Fin t) (Fin s))
    {T T' : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (hT' : D.IsEdgeDirection T') (q : Fin t ⊕ Fin s → Convergence.Space)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Convergence.Space) :
    D.directionFormValue T q w = D.directionFormValue T' q w := by
  rw [Convergence.directionFormValue_eq_pairForm D hT,
    Convergence.directionFormValue_eq_pairForm D hT', card_edgeDirection hT hT',
    Convergence.pairForm_tails (Convergence.pair_involutive D)
      (Convergence.mem_iff_pair_notMem hT) (Convergence.mem_iff_pair_notMem hT')
      (fun h => by simp [D.pair_pair]) (fun h => by simp [Convergence.edgeVelocity, D.pair_pair])]

/-- A bijection of the half-edges carries directions of edges to directions of edges. -/
theorem isEdgeDirection_map (e : HalfEdge (Fin t) (Fin s) ≃ HalfEdge (Fin t') (Fin s'))
    {D : Diagram (Fin t) (Fin s)} {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) : (D.map e).IsEdgeDirection (T.map e.toEmbedding) := by
  intro h
  obtain ⟨h, rfl⟩ := e.surjective h
  simpa [map_pair_apply] using hT h

/-- A bijection of the half-edges over a map of the vertices renames the positions and the
vectors of the value of the direction forms. -/
theorem directionFormValue_map {e : HalfEdge (Fin t) (Fin s) ≃ HalfEdge (Fin t') (Fin s')}
    {φ : Fin t ⊕ Fin s → Fin t' ⊕ Fin s'} (hφ : ∀ h, vertexOf (e h) = φ (vertexOf h))
    (D : Diagram (Fin t) (Fin s)) (T : Finset (HalfEdge (Fin t) (Fin s)))
    (q : Fin t' ⊕ Fin s' → Convergence.Space)
    (w : HalfEdge (Fin t') (Fin s') → Fin t' ⊕ Fin s' → Convergence.Space) :
    (D.map e).directionFormValue (T.map e.toEmbedding) q w =
      D.directionFormValue T (q ∘ φ) fun h => w (e h) ∘ φ := by
  simp only [directionFormValue, Finset.card_map]
  congr 1
  refine Fintype.sum_equiv e.symm.permCongr _ _ fun σ => ?_
  rw [Finset.prod_map]
  refine congrArg₂ (· * ·) (by simp [Equiv.Perm.sign_permCongr])
    (Finset.prod_congr rfl fun h _ => ?_)
  simp [hφ, Equiv.permCongr_def]

/-- A permutation of the vectors changes the value of the direction forms by its sign. -/
theorem directionFormValue_perm (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (q : Fin t ⊕ Fin s → Convergence.Space)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Convergence.Space)
    (g : Equiv.Perm (HalfEdge (Fin t) (Fin s))) :
    D.directionFormValue T q (w ∘ g) =
      ((Equiv.Perm.sign g : ℤ) : ℝ) * D.directionFormValue T q w := by
  rw [Convergence.directionFormValue_eq_pairForm D hT,
    Convergence.directionFormValue_eq_pairForm D hT, AlternatingMap.map_perm, Units.smul_def,
    zsmul_eq_mul]
  ring

/-- The configuration space integral can be computed with any directions of the edges. -/
theorem knotConfigurationDensity_eq (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (γ : ℝ → Convergence.Space) :
    D.knotConfigurationDensity T γ = D.knotConfigurationDensity D.edgeTails γ :=
  funext fun _ => directionFormValue_tails D hT (isEdgeDirection_edgeTails D) _ _

/-- The configuration space integral can be computed with any directions of the edges. -/
theorem knotConfigurationIntegral_eq (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (γ : ℝ → Convergence.Space) :
    ∫ c in D.knotConfigurationDomain γ, D.knotConfigurationDensity T γ c =
      D.knotConfigurationIntegral γ := by
  rw [knotConfigurationDensity_eq D hT, knotConfigurationIntegral]

section Rename

variable (f : Fin t ≃ Fin t') (g : Fin s ≃ Fin s')

/-- The vertex of a renamed half-edge. -/
theorem vertexOf_halfEdgeEquiv {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) (h : HalfEdge V L) :
    vertexOf (halfEdgeEquiv f g h) = Sum.map f g (vertexOf h) := by
  rcases h with ⟨v, i⟩ | l <;> rfl

/-- The configuration of the renamed vertices. -/
def renameConfig : Config t' s' ≃ᵐ Config t s :=
  (MeasurableEquiv.piCongrLeft (fun _ => ℝ) g.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Convergence.Space) f.symm)

@[simp]
theorem renameConfig_fst (c : Config t' s') (l : Fin s) : (renameConfig f g c).1 l = c.1 (g l) := by
  show (MeasurableEquiv.piCongrLeft (fun _ => ℝ) g.symm) c.1 l = _
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

@[simp]
theorem renameConfig_snd (c : Config t' s') (v : Fin t) : (renameConfig f g c).2 v = c.2 (f v) := by
  show (MeasurableEquiv.piCongrLeft (fun _ => Convergence.Space) f.symm) c.2 v = _
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- Renaming keeps the volume. -/
theorem measurePreserving_renameConfig : MeasurePreserving (renameConfig f g) :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) g.symm).prod
    (volume_measurePreserving_piCongrLeft (fun _ => Convergence.Space) f.symm)

/-- The points of the renamed vertices. -/
theorem knotPosition_renameConfig (γ : ℝ → Convergence.Space) (c : Config t' s') :
    knotPosition γ c ∘ Sum.map f g = knotPosition γ (renameConfig f g c) := by
  funext a
  rcases a with v | l <;> simp [knotPosition]

/-- The coordinate vectors of the renamed half-edges. -/
theorem knotCoordinateVector_renameConfig (γ : ℝ → Convergence.Space) (c : Config t' s')
    (h : HalfEdge (Fin t) (Fin s)) :
    knotCoordinateVector γ c (halfEdgeEquiv f g h) ∘ Sum.map f g =
      knotCoordinateVector γ (renameConfig f g c) h := by
  funext a
  rcases h with ⟨v, i⟩ | l <;> rcases a with w | m <;>
    simp [knotCoordinateVector, Pi.single_apply]

/-- The density of a renamed diagram. -/
theorem knotConfigurationDensity_rename (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (γ : ℝ → Convergence.Space)
    {T' : Finset (HalfEdge (Fin t') (Fin s'))}
    (hT' : (D.map (halfEdgeEquiv f g)).IsEdgeDirection T') (c : Config t' s') :
    (D.map (halfEdgeEquiv f g)).knotConfigurationDensity T' γ c =
      D.knotConfigurationDensity T γ (renameConfig f g c) := by
  rw [knotConfigurationDensity,
    directionFormValue_tails _ hT' (isEdgeDirection_map _ hT),
    directionFormValue_map (vertexOf_halfEdgeEquiv f g), knotPosition_renameConfig,
    knotConfigurationDensity]
  simp only [knotCoordinateVector_renameConfig]

/-- A renaming of diagrams has no small loop exactly when the diagram has none. -/
theorem isLoopFree_rename_iff {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) (D : Diagram V L) :
    (D.map (halfEdgeEquiv f g)).IsLoopFree ↔ D.IsLoopFree := by
  unfold IsLoopFree
  rw [← (halfEdgeEquiv f g).forall_congr_right]
  refine forall_congr' fun h => ?_
  rw [map_pair_apply, vertexOf_halfEdgeEquiv, vertexOf_halfEdgeEquiv]
  exact not_congr (Function.Injective.sumMap f.injective g.injective).eq_iff

variable {f g}

/-- The configurations of a renamed diagram. -/
theorem renameConfig_preimage_domain
    (hg : ((List.finRange s).map g).IsRotated (List.finRange s')) (D : Diagram (Fin t) (Fin s))
    (γ : ℝ → Convergence.Space) :
    renameConfig f g ⁻¹' D.knotConfigurationDomain γ =
      (D.map (halfEdgeEquiv f g)).knotConfigurationDomain γ := by
  ext c
  simp only [knotConfigurationDomain, Set.mem_preimage, Set.mem_ofPred_eq, renameConfig_fst]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact g.forall_congr_left.trans (forall_congr' fun l => by simp)
  · constructor
    · rintro ⟨r, hr, hp⟩
      exact ⟨r.map g, (hr.map g).trans hg, List.pairwise_map.2 hp⟩
    · rintro ⟨r, hr, hp⟩
      refine ⟨r.map g.symm, ?_, ?_⟩
      · have := (hr.trans hg.symm).map g.symm
        simpa [List.map_map] using this
      · exact List.pairwise_map.2 (hp.imp fun h => by simpa using h)
  · rw [← knotPosition_renameConfig]
    exact ⟨fun h => by
        have hinj := h.comp (Equiv.sumCongr f g).symm.injective
        rwa [Function.comp_assoc, show Sum.map (⇑f) (⇑g) = ⇑(Equiv.sumCongr f g) from rfl,
          Equiv.self_comp_symm,
          Function.comp_id] at hinj,
      fun h => h.comp (Function.Injective.sumMap f.injective g.injective)⟩

/-- A renaming keeps a leg in every component. -/
theorem isLegLinked_rename {V W L M : Type*} (f : V ≃ W) (g : L ≃ M) {D : Diagram V L}
    (h : D.IsLegLinked) : (D.map (halfEdgeEquiv f g)).IsLegLinked := fun w => by
  obtain ⟨l, hl⟩ := h (f.symm w)
  exact ⟨g l, by simpa using hl.map_equiv f g⟩

/-- A renaming that keeps the cyclic order of the legs keeps the class. -/
theorem closedClass_rename (k : Type*) [Field k] [CharZero k]
    (hg : ((List.finRange s).map g).IsRotated (List.finRange s')) (D : Diagram (Fin t) (Fin s)) :
    (D.map (halfEdgeEquiv f g)).closedClass k = D.closedClass k := by
  by_cases h : D.IsLegLinked
  · rw [closedClass, closedClass, dif_pos (isLegLinked_rename f g h), dif_pos h]
    exact TangleSpace.of_iso ⟨f, g, rfl, fun _ => hg.symm⟩
  · have h' : ¬(D.map (halfEdgeEquiv f g)).IsLegLinked := fun h' => h (by
      have h'' := isLegLinked_rename f.symm g.symm h'
      rwa [map_map, show (halfEdgeEquiv f g).trans (halfEdgeEquiv f.symm g.symm) = Equiv.refl _
        from by ext x; rcases x with ⟨v, i⟩ | l <;> simp, map_refl] at h'')
    rw [closedClass, closedClass, dif_neg h', dif_neg h]

end Rename

section Reverse

variable (D : Diagram (Fin t) (Fin s)) (v : Fin t)

/-- A reversed vertex changes the sign of the density, the edges keeping their directions. -/
theorem knotConfigurationDensity_reverseVertex {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) {T' : Finset (HalfEdge (Fin t) (Fin s))}
    (hT' : (D.reverseVertex v).IsEdgeDirection T') (γ : ℝ → Convergence.Space) (c : Config t s) :
    (D.reverseVertex v).knotConfigurationDensity T' γ c = -D.knotConfigurationDensity T γ c := by
  set g : Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
    Equiv.swap (Sum.inl (v, 1)) (Sum.inl (v, 2)) with hg
  have hv : ∀ h, vertexOf (g h) = vertexOf h := by
    intro h
    rw [hg, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rfl
  rw [knotConfigurationDensity, directionFormValue_tails _ hT' (isEdgeDirection_map g hT)]
  show (D.map g).directionFormValue _ _ _ = _
  rw [directionFormValue_map (φ := id) (e := g) hv]
  show D.directionFormValue T _ (knotCoordinateVector γ c ∘ g) = _
  rw [directionFormValue_perm D hT, hg, Equiv.Perm.sign_swap (by simp), knotConfigurationDensity,
    Function.comp_id]
  simp

/-- A reversed vertex changes the sign of the integral. -/
theorem knotConfigurationIntegral_reverseVertex (γ : ℝ → Convergence.Space) :
    (D.reverseVertex v).knotConfigurationIntegral γ = -D.knotConfigurationIntegral γ := by
  rw [knotConfigurationIntegral, knotConfigurationIntegral, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun c =>
    knotConfigurationDensity_reverseVertex D v (isEdgeDirection_edgeTails D)
      (isEdgeDirection_edgeTails _) γ c)

/-- A reversed vertex changes the sign of the class. -/
theorem closedClass_reverseVertex (k : Type*) [Field k] [CharZero k] :
    (D.reverseVertex v).closedClass k = -D.closedClass k := by
  by_cases h : D.IsLegLinked
  · have h' : (D.reverseVertex v).IsLegLinked := fun u =>
      (h u).imp fun _ hl => Linked.conj_swap_slots v 1 2 hl
    rw [closedClass, closedClass, dif_pos h', dif_pos h]
    exact TangleSpace.of_swapSlots (D.toTangleDiagram h) v (by decide : (1 : Fin 3) ≠ 2)
  · have h' : ¬(D.reverseVertex v).IsLegLinked := fun h' => h fun u =>
      (h' u).imp fun _ hl => by
        have := Linked.conj_swap_slots v 1 2 hl
        rwa [reverseVertex, conj_swap_conj_swap] at this
    rw [closedClass, closedClass, dif_neg h', dif_neg h, neg_zero]

/-- The product of the integral and the class does not see the orientation of a vertex. -/
theorem knotConfigurationIntegral_smul_closedClass_reverseVertex (γ : ℝ → Convergence.Space) :
    (D.reverseVertex v).knotConfigurationIntegral γ • (D.reverseVertex v).closedClass ℝ =
      D.knotConfigurationIntegral γ • D.closedClass ℝ := by
  rw [knotConfigurationIntegral_reverseVertex, closedClass_reverseVertex, neg_smul, smul_neg,
    neg_neg]

end Reverse

end Jacobi.Invariance
