/-
The sums over named diagrams as sums over classes, weighted by automorphisms.
-/
import Canon.Jacobi.KnotAnomaly
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Canon.Lemmas.Jacobi.Invariance.Renaming

/-!
# Namings and automorphisms

The namings of the diagrams on the circle with `t` trivalent vertices and `s` legs are permuted by
the group of renamings: permutations of the vertices, of the slots at each of them and rotations
of the legs.  It has `circleNamingCount t s` elements, and integral times class is invariant under
it, so the sum over the named diagrams divided by that number is the sum over the classes, each
divided by the number of its automorphisms.  On the line the legs are not moved.

## Main results

* `Jacobi.NamingOrbits.card_circleRenamings`, `Jacobi.NamingOrbits.card_lineRenamings`;
* `Jacobi.NamingOrbits.integral_smul_class_map`, `Jacobi.NamingOrbits.anomaly_smul_class_map`;
* `Jacobi.NamingOrbits.inv_card_smul_sum_eq`;
* `Jacobi.NamingOrbits.exists_classes_knotConfigurationTerm`,
  `Jacobi.NamingOrbits.exists_classes_anomalyPart`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory

noncomputable section

namespace Jacobi.NamingOrbits

open Diagram TangleDiagram Invariance

variable {t s m : ℕ}

/-- The permutation of the half-edges by a permutation of the slots at each vertex. -/
def slotPerm (π : Fin t → Equiv.Perm (Fin 3)) : Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
  Equiv.sumCongr (Equiv.prodCongrRight π) (Equiv.refl _)

/-- A slot permutation keeps the vertices. -/
theorem vertexOf_slotPerm (π : Fin t → Equiv.Perm (Fin 3)) (h : HalfEdge (Fin t) (Fin s)) :
    vertexOf (slotPerm π h) = vertexOf h := by
  rcases h with ⟨v, i⟩ | l <;> rfl

/-- A relabel: slots, then vertices and legs. -/
def relabel (x : (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin 3))) × Equiv.Perm (Fin s)) :
    Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
  (slotPerm x.1.2).trans (halfEdgeEquiv x.1.1 x.2)

theorem relabel_inl (x : (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin 3))) × Equiv.Perm (Fin s))
    (v : Fin t) (i : Fin 3) : relabel x (Sum.inl (v, i)) = Sum.inl (x.1.1 v, x.1.2 v i) :=
  rfl

theorem relabel_inr (x : (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin 3))) × Equiv.Perm (Fin s))
    (l : Fin s) : relabel x (Sum.inr l) = Sum.inr (x.2 l) :=
  rfl

/-- Distinct data give distinct renamings. -/
theorem relabel_injective : Function.Injective (relabel (t := t) (s := s)) := by
  rintro ⟨⟨f, π⟩, g⟩ ⟨⟨f', π'⟩, g'⟩ h
  have h1 : ∀ v i, f v = f' v ∧ π v i = π' v i := fun v i => by
    simpa [relabel_inl] using Equiv.congr_fun h (Sum.inl (v, i))
  have h2 : ∀ l, g l = g' l := fun l => by
    simpa [relabel_inr] using Equiv.congr_fun h (Sum.inr l)
  obtain rfl : f = f' := Equiv.ext fun v => (h1 v 0).1
  obtain rfl : π = π' := funext fun v => Equiv.ext fun i => (h1 v i).2
  obtain rfl : g = g' := Equiv.ext h2
  rfl

open Classical in
/-- The renamings whose permutation of the legs lies in `R`. -/
def renamings (t : ℕ) (R : Subgroup (Equiv.Perm (Fin s))) :
    Subgroup (Equiv.Perm (HalfEdge (Fin t) (Fin s))) where
  carrier := {e | ∃ x, x.2 ∈ R ∧ relabel x = e}
  one_mem' := ⟨((1, fun _ => 1), 1), one_mem _, Equiv.ext fun h => by
    rcases h with ⟨v, i⟩ | l <;> rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨((x.1.1 * y.1.1, fun v => x.1.2 (y.1.1 v) * y.1.2 v), x.2 * y.2), mul_mem hx hy,
      Equiv.ext fun h => ?_⟩
    rcases h with ⟨v, i⟩ | l <;> rfl
  inv_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨((x.1.1⁻¹, fun v => (x.1.2 (x.1.1⁻¹ v))⁻¹), x.2⁻¹), inv_mem hx, ?_⟩
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun h => ?_)
    rcases h with ⟨v, i⟩ | l <;>
      simp [relabel_inl, relabel_inr]

theorem mem_renamings {R : Subgroup (Equiv.Perm (Fin s))}
    {e : Equiv.Perm (HalfEdge (Fin t) (Fin s))} :
    e ∈ renamings t R ↔ ∃ x, x.2 ∈ R ∧ relabel x = e :=
  Iff.rfl

/-- There are `t! 6 ^ t` renamings for each permutation of the legs. -/
theorem card_renamings (R : Subgroup (Equiv.Perm (Fin s))) :
    Nat.card (renamings t R) = t.factorial * 6 ^ t * Nat.card R := by
  have e : (Equiv.Perm (Fin t) × (Fin t → Equiv.Perm (Fin 3))) × R ≃ renamings t R :=
    Equiv.ofBijective (fun x => ⟨relabel (x.1, x.2.1), ⟨(x.1, x.2.1), x.2.2, rfl⟩⟩)
      ⟨fun x y h => by
        have := relabel_injective (congrArg Subtype.val h)
        exact Prod.ext (Prod.ext_iff.1 this).1 (Subtype.ext (Prod.ext_iff.1 this).2),
      fun e => by
        obtain ⟨x, hx, he⟩ := e.2
        exact ⟨(x.1, ⟨x.2, hx⟩), Subtype.ext he⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card]
  simp [Fintype.card_perm, Nat.factorial]

/-- The permutations of the legs that keep their cyclic order. -/
def rotations (s : ℕ) : Subgroup (Equiv.Perm (Fin s)) where
  carrier := {g | ((List.finRange s).map g).IsRotated (List.finRange s)}
  one_mem' := by simp [List.IsRotated.refl]
  mul_mem' := by
    intro g h hg hh
    show ((List.finRange s).map (g * h)).IsRotated _
    rw [Equiv.Perm.coe_mul, ← List.map_map]
    exact (hh.map g).trans hg
  inv_mem' := by
    intro g (hg : ((List.finRange s).map g).IsRotated _)
    have := (hg.map ⇑g⁻¹).symm
    simpa [List.map_map] using this

/-- The rotations are the cyclic shifts. -/
theorem card_rotations (s : ℕ) : Nat.card (rotations s) = max 1 s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have : Subsingleton (rotations 0) := inferInstance
    simp
  have : NeZero s := ⟨hs.ne'⟩
  have e : Fin s ≃ rotations s := Equiv.ofBijective
    (fun j => ⟨finCycle j, isRotated_map_finCycle j⟩)
    ⟨fun i j h => by
      simpa using Equiv.congr_fun (congrArg Subtype.val h) 0,
    fun g => by
      obtain ⟨n, hn⟩ : ∃ n, (List.finRange s).rotate n = (List.finRange s).map g.1 := g.2.symm
      refine ⟨⟨n % s, Nat.mod_lt _ hs⟩, Subtype.ext (Equiv.ext fun i => ?_)⟩
      have := congrArg (fun l : List (Fin s) => l[i.1]?) hn
      simp [i.2] at this
      refine Fin.ext ?_
      simp [← this, Fin.val_add, Nat.add_mod_mod]⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin, max_eq_right hs]

/-- The renamings of the diagrams on the circle are as many as the namings. -/
theorem card_circleRenamings (t s : ℕ) :
    Nat.card (renamings t (rotations s)) = circleNamingCount t s := by
  rw [card_renamings, card_rotations, circleNamingCount]

/-- The renamings of the diagrams on the line are as many as the namings. -/
theorem card_lineRenamings (t s : ℕ) :
    Nat.card (renamings t (⊥ : Subgroup (Equiv.Perm (Fin s)))) = lineNamingCount t := by
  rw [card_renamings, Subgroup.card_bot, mul_one, lineNamingCount]

/-- A permutation of the half-edges at every vertex changes the sign of the class. -/
theorem closedClass_map_of_vertexOf (k : Type*) [Field k] [CharZero k]
    (p : Equiv.Perm (HalfEdge (Fin t) (Fin s))) (hp : ∀ h, vertexOf (p h) = vertexOf h)
    (D : Diagram (Fin t) (Fin s)) :
    (D.map p).closedClass k = (Equiv.Perm.sign p : ℤ) • D.closedClass k := by
  induction hn : p.support.card using Nat.strong_induction_on generalizing p with
  | _ n ih => ?_
  rcases eq_or_ne p 1 with rfl | h1
  · rw [Equiv.Perm.one_def, map_refl]
    simp
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ x := by
    by_contra! h
    exact h1 (Equiv.ext h)
  rcases hxe : x with ⟨v, i⟩ | l
  swap
  · have h := hp x
    rw [hxe] at h hx
    rcases hl : p (Sum.inr l) with ⟨w, j⟩ | l' <;> rw [hl] at h hx <;> simp [vertexOf] at h
    exact absurd (congrArg Sum.inr h) hx
  have h := hp x
  rw [hxe] at h
  rcases hy : p (Sum.inl (v, i)) with ⟨w, j⟩ | l <;> rw [hy] at h <;> simp [vertexOf] at h
  subst h
  have hij : j ≠ i := fun e => hx (by rw [hxe, hy, e])
  set q : Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
    Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)) * p with hq
  have hpq : p = Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)) * q := by
    rw [hq, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsw : ∀ a : HalfEdge (Fin t) (Fin s),
      vertexOf (Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)) a) = vertexOf a := by
    intro a
    rw [Equiv.swap_apply_def]
    split_ifs with e e' <;> [rw [e]; rw [e']; skip] <;> rfl
  have hlt : q.support.card < n := by
    rw [← hn, hq, ← hy]
    exact Equiv.Perm.card_support_swap_mul (by rwa [← hxe])
  have hqv : ∀ a, vertexOf (q a) = vertexOf a := fun a => by
    rw [hq, Equiv.Perm.mul_apply, hsw, hp]
  have hswap : ∀ E : Diagram (Fin t) (Fin s),
      (E.conj (Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)))).closedClass k =
        -E.closedClass k := by
    intro E
    by_cases hE : E.IsLegLinked
    · have hE' : (E.conj (Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)))).IsLegLinked :=
        fun u => (hE u).imp fun _ hl => Linked.conj_swap_slots w i j hl
      rw [closedClass, closedClass, dif_pos hE', dif_pos hE]
      exact TangleSpace.of_swapSlots (E.toTangleDiagram hE) w hij.symm
    · have hE' : ¬(E.conj (Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)))).IsLegLinked :=
        fun hE' => hE fun u => (hE' u).imp fun _ hl => by
          have := Linked.conj_swap_slots w i j hl
          rwa [← conj_mul, Equiv.swap_mul_self, conj_one] at this
      rw [closedClass, closedClass, dif_neg hE', dif_neg hE, neg_zero]
  have hsign : Equiv.Perm.sign p = -Equiv.Perm.sign q := by
    rw [hpq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by simpa using hij.symm), neg_one_mul]
  conv_lhs => rw [hpq]
  rw [show D.map (Equiv.swap (Sum.inl (w, i)) (Sum.inl (w, j)) * q) = _ from conj_mul _ _ D,
    hswap, ih _ hlt q hqv rfl, hsign, Units.val_neg, neg_zsmul]

/-- A permutation of the half-edges at every vertex changes the sign of the density. -/
theorem directionFormValue_map_of_vertexOf (p : Equiv.Perm (HalfEdge (Fin t) (Fin s)))
    (hp : ∀ h, vertexOf (p h) = vertexOf h) (D : Diagram (Fin t) (Fin s))
    (q : Fin t ⊕ Fin s → Convergence.Space)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Convergence.Space) :
    (D.map p).directionFormValue (D.map p).edgeTails q w =
      ((Equiv.Perm.sign p : ℤ) : ℝ) * D.directionFormValue D.edgeTails q w := by
  rw [directionFormValue_tails _ (isEdgeDirection_edgeTails _)
    (isEdgeDirection_map p (isEdgeDirection_edgeTails D))]
  refine (directionFormValue_map (φ := id) hp D _ _ _).trans ?_
  simp only [Function.comp_id]
  exact directionFormValue_perm D (isEdgeDirection_edgeTails D) _ w p

/-- Integral times class does not see the naming of a diagram on the circle. -/
theorem integral_smul_class_map (γ : ℝ → Convergence.Space) (D : Diagram (Fin t) (Fin s))
    {e : Equiv.Perm (HalfEdge (Fin t) (Fin s))} (he : e ∈ renamings t (rotations s)) :
    (D.map e).knotConfigurationIntegral γ • (D.map e).closedClass ℝ =
      D.knotConfigurationIntegral γ • D.closedClass ℝ := by
  obtain ⟨⟨⟨f, π⟩, g⟩, hg, rfl⟩ := he
  have hI : ∀ E : Diagram (Fin t) (Fin s),
      (E.map (halfEdgeEquiv f g)).knotConfigurationIntegral γ = E.knotConfigurationIntegral γ := by
    intro E
    rw [knotConfigurationIntegral, ← renameConfig_preimage_domain hg,
      knotConfigurationIntegral]
    simp_rw [fun c => knotConfigurationDensity_rename f g E (isEdgeDirection_edgeTails E) γ
      (isEdgeDirection_edgeTails (E.map (halfEdgeEquiv f g))) c]
    exact (measurePreserving_renameConfig f g).setIntegral_preimage_emb
      (renameConfig f g).measurableEmbedding _ _
  rw [relabel, ← map_map, hI, closedClass_rename ℝ hg]
  have h := directionFormValue_map_of_vertexOf (slotPerm (s := s) π) (vertexOf_slotPerm π) D
  rw [closedClass_map_of_vertexOf ℝ _ (vertexOf_slotPerm π), knotConfigurationIntegral]
  simp only [knotConfigurationDensity, h, integral_const_mul, ← Int.cast_smul_eq_zsmul ℝ,
    smul_smul]
  rw [mul_comm, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp [knotConfigurationIntegral, knotConfigurationDensity, knotConfigurationDomain]

/-- Integral times class does not see the naming of a diagram on the line. -/
theorem anomaly_smul_class_map (D : Diagram (Fin t) (Fin (m + 2)))
    {e : Equiv.Perm (HalfEdge (Fin t) (Fin (m + 2)))} (he : e ∈ renamings t ⊥) :
    (D.map e).anomalyIntegral • (D.map e).closedClass ℝ =
      D.anomalyIntegral • D.closedClass ℝ := by
  obtain ⟨⟨⟨f, π⟩, g⟩, hg, rfl⟩ := he
  obtain rfl : g = 1 := Subgroup.mem_bot.1 hg
  have hrot : ((List.finRange (m + 2)).map (1 : Equiv.Perm (Fin (m + 2)))).IsRotated
      (List.finRange (m + 2)) := by simp [List.IsRotated.refl]
  let ψ : ((ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Convergence.Space)) ≃ᵐ
      ((ℝ × ℝ) × (Fin m → ℝ) × (Fin t → Convergence.Space)) :=
    (MeasurableEquiv.refl _).prodCongr ((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ => Convergence.Space) f.symm))
  have hψ : MeasurePreserving ψ := (MeasurePreserving.id volume).prod
    ((MeasurePreserving.id volume).prod
      (volume_measurePreserving_piCongrLeft (fun _ => Convergence.Space) f.symm))
  have hψ' : ∀ c v, (ψ c).2.2 v = c.2.2 (f v) := fun c v => by
    show (MeasurableEquiv.piCongrLeft (fun _ => Convergence.Space) f.symm) c.2.2 v = _
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hfst : ∀ c, (ψ c).1 = c.1 ∧ (ψ c).2.1 = c.2.1 := fun c => ⟨rfl, rfl⟩
  have hpos : ∀ c, linePosition c ∘ Sum.map f (1 : Equiv.Perm (Fin (m + 2))) =
      linePosition (ψ c) := fun c => by
    funext a
    rcases a with v | l <;> simp [linePosition, hψ', hfst]
  have hframe : ∀ c h, lineFrame c (halfEdgeEquiv f (1 : Equiv.Perm (Fin (m + 2))) h) ∘
      Sum.map f (1 : Equiv.Perm (Fin (m + 2))) = lineFrame (ψ c) h := fun c h => by
    rcases h with ⟨v, i⟩ | l
    · funext a
      rcases a with w | l' <;> simp [lineFrame, Pi.single_apply]
    · funext a
      simp only [lineFrame, halfEdgeEquiv, Sum.elim_inr]
      by_cases h0 : l = 0
      · rcases a with w | l' <;> simp [h0, hfst]
      · by_cases h1 : l = Fin.last (m + 1)
        · rcases a with w | l' <;> simp [h1, hfst]
        · rcases a with w | l' <;> simp [h0, h1, hfst, Pi.single_apply]
  have hI : ∀ E : Diagram (Fin t) (Fin (m + 2)),
      (E.map (halfEdgeEquiv f (1 : Equiv.Perm (Fin (m + 2))))).anomalyIntegral =
        E.anomalyIntegral := by
    intro E
    have hdens : ∀ c, (E.map (halfEdgeEquiv f (1 : Equiv.Perm (Fin (m + 2))))).anomalyDensity c =
        E.anomalyDensity (ψ c) := fun c => by
      rw [anomalyDensity, directionFormValue_tails _ (isEdgeDirection_edgeTails _)
        (isEdgeDirection_map _ (isEdgeDirection_edgeTails E)),
        directionFormValue_map (vertexOf_halfEdgeEquiv f _), hpos, anomalyDensity]
      simp only [hframe]
    have hdom : ψ ⁻¹' E.anomalyDomain =
        (E.map (halfEdgeEquiv f (1 : Equiv.Perm (Fin (m + 2))))).anomalyDomain := by
      ext c
      simp only [anomalyDomain, Set.mem_preimage, Set.mem_ofPred_eq, ← hpos, hfst]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      exact Function.Injective.of_comp_iff' (linePosition c)
        (Equiv.sumCongr f (1 : Equiv.Perm (Fin (m + 2)))).bijective
    rw [anomalyIntegral, ← hdom]
    simp_rw [hdens]
    exact hψ.setIntegral_preimage_emb ψ.measurableEmbedding _ _
  rw [relabel, ← map_map, hI, closedClass_rename ℝ hrot]
  have h := directionFormValue_map_of_vertexOf (slotPerm (s := m + 2) π) (vertexOf_slotPerm π) D
  rw [closedClass_map_of_vertexOf ℝ _ (vertexOf_slotPerm π), anomalyIntegral]
  simp only [anomalyDensity, h, integral_const_mul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  rw [mul_comm, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp [anomalyIntegral, anomalyDensity, anomalyDomain]

/-- A relabel keeps the small loops away. -/
theorem isLoopFree_map {R : Subgroup (Equiv.Perm (Fin s))}
    {e : Equiv.Perm (HalfEdge (Fin t) (Fin s))} (he : e ∈ renamings t R)
    {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree) : (D.map e).IsLoopFree := by
  obtain ⟨⟨⟨f, π⟩, g⟩, -, rfl⟩ := he
  rw [relabel, ← map_map, isLoopFree_rename_iff]
  intro h
  obtain ⟨h, rfl⟩ := (slotPerm π).surjective h
  rw [map_pair_apply, vertexOf_slotPerm, vertexOf_slotPerm]
  exact hD h

/-- The automorphisms of a named diagram: the renamings that keep it. -/
def automorphisms (G : Subgroup (Equiv.Perm (HalfEdge (Fin t) (Fin s))))
    (D : Diagram (Fin t) (Fin s)) : Subgroup (Equiv.Perm (HalfEdge (Fin t) (Fin s))) where
  carrier := {e | e ∈ G ∧ D.map e = D}
  one_mem' := ⟨one_mem G, conj_one D⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    show D.conj (a * b) = D
    rw [conj_mul, show D.conj b = D from hb.2]
    exact ha.2⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, by
    show D.conj a⁻¹ = D
    conv_lhs => rw [← ha.2]
    rw [← conj_mul, inv_mul_cancel, conj_one]⟩

open Classical in
/-- **Namings against automorphisms.**  An invariant sum over named diagrams divided by the
number of renamings is the sum over one diagram of each class divided by its automorphisms. -/
theorem inv_card_smul_sum_eq (G : Subgroup (Equiv.Perm (HalfEdge (Fin t) (Fin s))))
    (S : Finset (Diagram (Fin t) (Fin s))) (hS : ∀ D ∈ S, ∀ e ∈ G, D.map e ∈ S)
    (F : Diagram (Fin t) (Fin s) → ClosedSpace ℝ) (hF : ∀ D, ∀ e ∈ G, F (D.map e) = F D) :
    ∃ C : Finset (Diagram (Fin t) (Fin s)), C ⊆ S ∧
      (∀ D ∈ S, ∃! E, E ∈ C ∧ ∃ e ∈ G, E.map e = D) ∧
      (Nat.card G : ℝ)⁻¹ • ∑ D ∈ S, F D =
        ∑ E ∈ C, (Nat.card (automorphisms G E) : ℝ)⁻¹ • F E := by
  let r : Setoid (Diagram (Fin t) (Fin s)) :=
    { r := fun D E => ∃ e ∈ G, D.map e = E
      iseqv := ⟨fun D => ⟨1, one_mem G, conj_one D⟩,
        fun {D E} ⟨e, he, h⟩ => ⟨e⁻¹, inv_mem he, by
          rw [← h]
          show (D.conj e).conj e⁻¹ = D
          rw [← conj_mul, inv_mul_cancel, conj_one]⟩,
        fun {D E E'} ⟨e, he, h⟩ ⟨e', he', h'⟩ => ⟨e' * e, mul_mem he' he, by
          show D.conj (e' * e) = E'
          rw [conj_mul, show D.conj e = E from h]
          exact h'⟩⟩ }
  let rep : Diagram (Fin t) (Fin s) → Diagram (Fin t) (Fin s) :=
    fun D => (Quotient.mk r D).out
  have hrep : ∀ D, ∃ e ∈ G, (rep D).map e = D := fun D => Quotient.mk_out (s := r) D
  have hrep' : ∀ {D E}, (∃ e ∈ G, D.map e = E) → rep D = rep E := fun {D E} h =>
    congrArg Quotient.out (Quotient.sound (s := r) h)
  have hin : ∀ D ∈ S, rep D ∈ S := fun D hD => by
    obtain ⟨e, he, h⟩ := r.iseqv.symm (hrep D)
    exact h ▸ hS D hD e he
  refine ⟨S.image rep, fun E hE => ?_, fun D hD => ?_, ?_⟩
  · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.1 hE
    exact hin D hD
  · refine ⟨rep D, ⟨Finset.mem_image_of_mem _ hD, hrep D⟩, ?_⟩
    rintro E ⟨hE, hED⟩
    obtain ⟨D', -, rfl⟩ := Finset.mem_image.1 hE
    exact hrep' (r.iseqv.trans (r.iseqv.symm (hrep D')) (hED : r.r (rep D') D))
  rw [← Finset.sum_fiberwise_of_maps_to (fun D hD => Finset.mem_image_of_mem rep hD),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun E hE => ?_
  obtain ⟨D₀, hD₀, rfl⟩ := Finset.mem_image.1 hE
  set E := rep D₀ with hEdef
  have hES : E ∈ S := hin D₀ hD₀
  have hconst : ∀ D ∈ S.filter (fun D => rep D = E), F D = F E := fun D hD => by
    obtain ⟨e, he, h⟩ := hrep D
    rw [(Finset.mem_filter.1 hD).2] at h
    rw [← h, hF E e he]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  -- orbit times stabiliser
  have hcard : Nat.card G =
      (S.filter fun D => rep D = E).card * Nat.card (automorphisms G E) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun e : G => E.map e.1)
        (t := S.filter fun D => rep D = E) (fun e _ => by
          refine Finset.mem_filter.2 ⟨hS E hES e.1 e.2, ?_⟩
          rw [← hrep' (D := E) ⟨e.1, e.2, rfl⟩, hEdef]
          exact hrep' (hrep D₀))]
    rw [Finset.sum_const_nat fun D hD => ?_]
    obtain ⟨e₀, he₀, he₀'⟩ : ∃ e ∈ G, E.map e = D := by
      obtain ⟨e, he, h⟩ := hrep D
      exact ⟨e, he, by rwa [(Finset.mem_filter.1 hD).2] at h⟩
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun e => ⟨e₀⁻¹ * e.1.1, mul_mem (inv_mem he₀) e.1.2, ?_⟩
        invFun := fun a => ⟨⟨e₀ * a.1, mul_mem he₀ a.2.1⟩, ?_⟩
        left_inv := fun e => by simp
        right_inv := fun a => by simp }
    · have h := (Finset.mem_filter.1 e.2).2
      show E.conj (e₀⁻¹ * e.1.1) = E
      rw [conj_mul, show E.conj e.1.1 = D from h, ← he₀']
      show (E.conj e₀).conj e₀⁻¹ = E
      rw [← conj_mul, inv_mul_cancel, conj_one]
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      show E.conj (e₀ * a.1) = D
      rw [conj_mul, show E.conj a.1 = E from a.2.2]
      exact he₀'
  have hpos : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [hcard] at hpos ⊢
  push_cast at hpos ⊢
  field_simp
  exact div_self (left_ne_zero_of_mul hpos)

/-- **The series is the sum over the classes of integral times class divided by the number of
automorphisms.** -/
theorem exists_classes_knotConfigurationTerm (γ : ℝ → Convergence.Space) (n : ℕ) :
    ∃ C : (s : ℕ) → Finset (Diagram (Fin (2 * n - s)) (Fin s)),
      (∀ s, ∀ D : Diagram (Fin (2 * n - s)) (Fin s), D.IsLoopFree →
        ∃! E, E ∈ C s ∧ ∃ e ∈ renamings (2 * n - s) (rotations s), E.map e = D) ∧
      (∀ s, ∀ E ∈ C s, E.IsLoopFree) ∧
      knotConfigurationTerm ℝ γ n = ∑ s ∈ Finset.range (2 * n + 1), ∑ E ∈ C s,
        (Nat.card (automorphisms (renamings (2 * n - s) (rotations s)) E) : ℝ)⁻¹ •
          (E.knotConfigurationIntegral γ • E.closedClass ℝ) := by
  choose C hC₁ hC₂ hC₃ using fun s : ℕ =>
    inv_card_smul_sum_eq (renamings (2 * n - s) (rotations s)) (loopFree (2 * n - s) s)
      (fun D hD e he => mem_loopFree.2 (isLoopFree_map he (mem_loopFree.1 hD)))
      (fun D => D.knotConfigurationIntegral γ • D.closedClass ℝ)
      fun D e he => integral_smul_class_map γ D he
  refine ⟨C, fun s D hD => hC₂ s D (mem_loopFree.2 hD),
    fun s E hE => mem_loopFree.1 (hC₁ s hE), ?_⟩
  simp only [knotConfigurationTerm, Algebra.algebraMap_self, RingHom.id_apply,
    finsum_mem_isLoopFree]
  exact Finset.sum_congr rfl fun s _ => by rw [← hC₃, card_circleRenamings]

/-- **The anomaly is the sum over the classes of integral times class divided by the number of
automorphisms that fix the legs.** -/
theorem exists_classes_anomalyPart (t m : ℕ) :
    ∃ C : Finset (Diagram (Fin t) (Fin (m + 2))),
      (∀ D : Diagram (Fin t) (Fin (m + 2)), D.IsLoopFree →
        ∃! E, E ∈ C ∧ ∃ e ∈ renamings t ⊥, E.map e = D) ∧
      (∀ E ∈ C, E.IsLoopFree) ∧
      anomalyPart ℝ t m = ∑ E ∈ C, (Nat.card (automorphisms (renamings t ⊥) E) : ℝ)⁻¹ •
        (E.anomalyIntegral • E.closedClass ℝ) := by
  obtain ⟨C, hC₁, hC₂, hC₃⟩ := inv_card_smul_sum_eq (renamings t ⊥) (loopFree t (m + 2))
    (fun D hD e he => mem_loopFree.2 (isLoopFree_map he (mem_loopFree.1 hD)))
    (fun D => D.anomalyIntegral • D.closedClass ℝ) fun D e he => anomaly_smul_class_map D he
  refine ⟨C, fun D hD => hC₂ D (mem_loopFree.2 hD), fun E hE => mem_loopFree.1 (hC₁ hE), ?_⟩
  rw [← hC₃, card_lineRenamings]
  simp only [anomalyPart, Algebra.algebraMap_self, RingHom.id_apply, finsum_mem_isLoopFree]

end Jacobi.NamingOrbits

end
