/-
The map from chord diagrams to closed Jacobi diagrams respects the products.
-/
import Canon.Jacobi.ChordSpace
import Canon.ChordDiagram.Algebra

/-!
# The map from chord diagrams to closed diagrams respects the products

The connected sum of the closed diagrams of two words is the closed diagram of the two words
written one after the other (`Jacobi.unionAt_chordTangle_iso`). Hence the map `λ` from the
algebra of chord diagrams on a circle to the algebra of closed Jacobi diagrams is multiplicative
(`Jacobi.ofChordSpace_mul`) and sends the unit to the unit (`Jacobi.ofChordSpace_one`).
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleDiagram

/-- The connected sum of the closed diagrams of two words is the closed diagram of the two words
written one after the other, whatever the letters are renamed to, as long as every letter of the
long word occurs twice in it. -/
theorem unionAt_chordTangle_iso {u w : List ℕ} (hu : ∀ a ∈ u, u.count a = 2)
    (hw : ∀ a ∈ w, w.count a = 2) (f g : ℕ → ℕ)
    (hv : ∀ a ∈ u.map f ++ w.map g, (u.map f ++ w.map g).count a = 2) :
    Iso (fun _ : Unit => SiteKind.circle) (unionAt () (chordTangle u hu) (chordTangle w hw))
      (chordTangle (u.map f ++ w.map g) hv) := by
  set τ : Fin u.length ⊕ Fin w.length → Fin u.length ⊕ Fin w.length :=
    Sum.map (chordPartner u) (chordPartner w) with hτdef
  have hτ : Function.Involutive τ := by
    rintro (i | j)
    · exact congrArg Sum.inl (chordPartner_involutive hu i)
    · exact congrArg Sum.inr (chordPartner_involutive hw j)
  have hτ' : ∀ x, τ x ≠ x := by
    rintro (i | j) h
    · exact chordPartner_ne hu i (Sum.inl_injective h)
    · exact chordPartner_ne hw j (Sum.inr_injective h)
  set ls : List (Fin u.length ⊕ Fin w.length) :=
    (List.finRange u.length).map Sum.inl ++ (List.finRange w.length).map Sum.inr with hls
  have hnd : ls.Nodup := by
    refine List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective)
      ((List.nodup_finRange _).map Sum.inr_injective) ?_
    intro a ha hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, -, hy⟩ := List.mem_map.mp hb
    exact Sum.inr_ne_inl hy
  have hmem : ∀ x, x ∈ ls := by
    rintro (i | j)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
  have h1 : Iso (fun _ : Unit => SiteKind.circle)
      (unionAt () (chordTangle u hu) (chordTangle w hw))
      (pairingTangle τ hτ hτ' ls hnd hmem) := by
    refine Iso.of_pair (D := unionAt () (chordTangle u hu) (chordTangle w hw))
      (E := pairingTangle τ hτ hτ' ls hnd hmem) (Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0))
      (Equiv.refl (Fin u.length ⊕ Fin w.length)) ?_ ?_
    · rintro (⟨v | v, _⟩ | i | j)
      · exact v.elim0
      · exact v.elim0
      · rfl
      · rfl
    · intro s
      refine SiteKind.SameLegs.of_eq _ ?_
      change ls = ((if s = () then (List.finRange u.length).map Sum.inl else [])
        ++ (List.finRange w.length).map Sum.inr).map id
      rw [if_pos rfl, List.map_id]
  set c : Fin u.length ⊕ Fin w.length → ℕ :=
    Sum.elim (fun i => f (u.get i)) (fun j => g (w.get j)) with hc
  have hmap : ls.map c = u.map f ++ w.map g := by
    rw [hls, List.map_append, List.map_map, List.map_map]
    congr 1
    · calc (List.finRange u.length).map (c ∘ Sum.inl)
          = ((List.finRange u.length).map u.get).map f := by rw [List.map_map]; rfl
        _ = u.map f := by rw [List.map_get_finRange]
    · calc (List.finRange w.length).map (c ∘ Sum.inr)
          = ((List.finRange w.length).map w.get).map g := by rw [List.map_map]; rfl
        _ = w.map g := by rw [List.map_get_finRange]
  have hv' : ∀ a ∈ ls.map c, (ls.map c).count a = 2 := by
    rw [hmap]
    exact hv
  have hcτ : ∀ x, c (τ x) = c x := by
    rintro (i | j)
    · exact congrArg f ((chordPartner_spec hu i _).mp rfl).2
    · exact congrArg g ((chordPartner_spec hw j _).mp rfl).2
  have h2 := pairingTangle_iso_chordTangle hτ hτ' ls hnd hmem c hcτ hv'
  rw [chordTangle_eq_of_eq hmap hv' hv] at h2
  exact h1.trans h2

variable (k : Type*) [CommRing k]

/-- The map `λ` sends the class of a chord diagram to the class of its closed diagram. -/
theorem ofChordSpace_of (D : OnCircles 1) :
    ofChordSpace k (ChordDiagram.Space.of k D) = TangleSpace.of k _ (ofChordDiagram D) := by
  change Finsupp.lift (ClosedSpace k) k (OnCircles 1)
    (fun D => TangleSpace.of k _ (ofChordDiagram D)) (Finsupp.single D 1) = _
  rw [Finsupp.lift_apply,
    Finsupp.sum_single_index (zero_smul k (TangleSpace.of k _ (ofChordDiagram D))), one_smul]

/-- The map `λ` sends the class of the chord diagram of a Gauss code to the class of the closed
diagram of its word. -/
theorem ofChordSpace_of_mk {w : Fin 1 → List ℕ} (hw : IsCode w) :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk w hw))
      = TangleSpace.of k _ (chordTangle (w 0) (count_eq_two_of_isCode hw)) := by
  rw [ofChordSpace_of, ofChordDiagram_eq_of_chordTangle]

variable [Invertible (2 : k)]

/-- The map `λ` respects the products: the connected sum of chord diagrams goes to the connected
sum of closed diagrams. -/
theorem ofChordSpace_connectedSum (a b : ChordDiagram.Space k 1) :
    ofChordSpace k (ChordDiagram.Space.connectedSum 0 a b)
      = TangleSpace.connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
        (ofChordSpace k a) (ofChordSpace k b) := by
  have h1 : ∀ A : OnCircles 1,
      (ofChordSpace k).comp (ChordDiagram.Space.connectedSum 0 (ChordDiagram.Space.of k A))
        = (TangleSpace.connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)
            (ofChordSpace k (ChordDiagram.Space.of k A))).comp (ofChordSpace k) := by
    intro A
    refine ChordDiagram.Space.hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hword : sumWords 0 u w 0 = (u 0).map (fun a => 2 * a + 1) ++ (w 0).map (fun a => 2 * a) := by
      unfold sumWords spliceWords prependAt
      rw [Function.update_self]
    have hv : ∀ a ∈ (u 0).map (fun a => 2 * a + 1) ++ (w 0).map (fun a => 2 * a),
        ((u 0).map (fun a => 2 * a + 1) ++ (w 0).map (fun a => 2 * a)).count a = 2 := by
      rw [← hword]
      exact count_eq_two_of_isCode (hu.sumWords 0 hw)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ChordDiagram.Space.connectedSum_of_mk_eq_of,
      ofChordSpace_of_mk, ofChordSpace_of_mk, ofChordSpace_of_mk, TangleSpace.connSum_of_of,
      chordTangle_eq_of_eq hword _ hv]
    exact TangleSpace.of_iso (unionAt_chordTangle_iso _ _ _ _ hv)
  have h2 : (ofChordSpace k).comp ((ChordDiagram.Space.connectedSum 0).flip b)
      = ((TangleSpace.connSum k (fun _ : Unit => SiteKind.circle) () (Or.inr rfl)).flip
          (ofChordSpace k b)).comp (ofChordSpace k) :=
    ChordDiagram.Space.hom_ext fun A => LinearMap.congr_fun (h1 A) b
  exact LinearMap.congr_fun h2 a

/-- The map `λ` from the algebra of chord diagrams on a circle to the algebra of closed Jacobi
diagrams is multiplicative. -/
theorem ofChordSpace_mul (a b : ChordDiagram.Space k 1) :
    ofChordSpace k (a * b) = ofChordSpace k a * ofChordSpace k b :=
  ofChordSpace_connectedSum k a b

end Jacobi

end
