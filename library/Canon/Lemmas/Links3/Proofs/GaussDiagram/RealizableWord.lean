import Canon.GaussDiagram.BasedRealizable
import Canon.Lemmas.GaussDiagram.BasedCut
import Canon.Lemmas.Links3.Proofs.GaussDiagram.Realizable
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.NormalForm
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.ShadowCover

/-!
# Planar Gauss words

A valid signed Gauss word lists the ends of the arrows of an official Gauss diagram on one circle,
`Published3.Links.SignedWord.circular`, and of a based Gauss diagram,
`Published3.Links.SignedWord.based`, from the base point on. The tabulation of the small knots calls
the word planar exactly when these diagrams are realizable.

## Main results

* `Published3.Links.SignedWord.isPlanarWord_iff_isRealizable`: planar words.
* `Published3.Links.SignedWord.planarShadow_iff_isRealizable`: the test for shadows.
-/

open GaussDiagramB VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

noncomputable section

namespace Published3.Links.SignedWord

variable {W : VolumeConjecture.Expansion.SignedWord}

/-- The visit at a position of a valid word. -/
def visitAt (h : W.Valid) : Fin (2 * W.size) ≃ Fin W.size × Bool :=
  (Equiv.ofBijective (fun v => (⟨W.position v, h.position_lt v⟩ : Fin (2 * W.size)))
    ⟨fun _ _ e => h.position_injective (congrArg Fin.val e),
      fun i => (h.exists_position_eq i.2).imp fun _ e => Fin.ext e⟩).symm

/-- The visit at a position is at this position. -/
theorem position_visitAt (h : W.Valid) (i : Fin (2 * W.size)) : W.position (visitAt h i) = i :=
  congrArg Fin.val ((visitAt h).symm_apply_apply i)

/-- The based Gauss diagram of a valid word: the points are the positions, an upper visit is the
tail of its arrow and the lower visit the head. -/
def based (h : W.Valid) : BasedGaussDiagram where
  arrows := W.size
  partner i := (visitAt h).symm (endFlip _ (visitAt h i))
  isHead i := !(visitAt h i).2
  sign i := if W.signs[(visitAt h i).1] then 1 else -1
  partner_partner i := by simp
  isHead_partner i := by simp
  sign_partner i := by simp

/-- The Gauss diagram of a valid word on one circle. -/
def circular (h : W.Valid) : GaussDiagramB 1 where
  arrows := W.size
  circle _ := ↑(List.ofFn fun i => endFlip _ (visitAt h i))
  sign a := if W.signs[a] then 1 else -1
  nodup _ := Cycle.nodup_coe_iff.2
    (List.nodup_ofFn.2 ((endFlip _).injective.comp (visitAt h).injective))
  mem_iff e := ⟨0, fun j => by
    rw [Cycle.mem_coe_iff, List.mem_ofFn]
    exact iff_of_true (((visitAt h).trans (endFlip _)).surjective e) (Subsingleton.elim _ _)⟩

/-- The based diagram of a word is its diagram on the circle, cut open at the base point. -/
theorem isCutOf_based (h : W.Valid) : (based h).IsCutOf (circular h) :=
  ⟨fun i => endFlip _ (visitAt h i), rfl, fun i => ⟨rfl,
    congrArg (·.1) ((visitAt h).apply_symm_apply (endFlip _ (visitAt h i))), rfl⟩⟩

/-- The diagram of a word on the circle is the diagram that the tabulation uses. -/
theorem toSuccessor_circular (h : W.Valid) : (circular h).toSuccessor = W.gauss := by
  have hn (v) : (circular h).toSuccessor.next v = W.gauss.next v := by
    obtain ⟨i, rfl⟩ := (visitAt h).surjective v
    have hlt : (i + 1) % (2 * W.size) < 2 * W.size := Nat.mod_lt _ i.pos
    have hflip (x : Fin W.size × Bool) : endFlip _ (endFlip _ x) = x := by simp
    have hn : (circular h).toSuccessor.next (visitAt h i) = visitAt h ⟨_, hlt⟩ :=
      (congrArg (endFlip W.size) (BasedGaussDiagram.next_pow_apply (D := based h) (G := circular h)
        ((visitAt h).trans (endFlip _)) rfl i 1)).trans (hflip _)
    refine h.position_injective ((congrArg W.position hn).trans ?_)
    rw [h.position_next, position_visitAt, position_visitAt]
  refine (Canon.GaussDiagram.mk.injEq ..).mpr ⟨rfl, ?_, heq_of_eq (Equiv.ext hn), heq_of_eq ?_⟩
  · by_cases h0 : W.signs = [] <;> simp [circular, h0]
  · simp [circular]

/-- The diagram of a word on the circle is realizable exactly when the word is planar. -/
theorem isRealizable_circular_iff (h : W.Valid) : (circular h).IsRealizable ↔ W.IsPlanarWord := by
  rw [GaussDiagrams.isRealizable_iff_isPlanar, toSuccessor_circular]
  exact ⟨fun hp => ⟨h, (Nat.eq_zero_or_pos W.size).imp_right fun h0 =>
    (isPlanar_diagram_iff h h0).1 hp⟩, fun hp => hp.isPlanar_diagram⟩

/-- **Planar words.**  A valid word is planar exactly when its based Gauss diagram is that of a long
knot. -/
theorem isPlanarWord_iff_isRealizable (h : W.Valid) :
    W.IsPlanarWord ↔ (based h).IsRealizable := by
  rw [← isRealizable_circular_iff h]
  exact ⟨fun hG => ⟨_, isCutOf_based h, hG⟩, fun ⟨_, hc, hG⟩ =>
    GaussDiagrams.isRealizable_of_iso hG (BasedGaussDiagram.iso_of_cut hc (isCutOf_based h))⟩

/-! ### Shadows -/

variable {n : ℕ} {p : List ℕ} {t o : List Bool}

open KernelChecker in
/-- The fast test for planarity of a shadow counts the faces correctly. -/
theorem planarShadow_iff_isPlanarShadow (hp : IsPairing n p) (hn : n ≤ 16) :
    planarShadow p t = true ↔ IsPlanarShadow p t := by
  have hlt : ∀ k < p.length, p.getD k 0 < p.length := fun k hk => by
    rw [hp.1] at hk ⊢
    exact (hp.2 k hk).1
  rw [IsPlanarShadow, shadowFaces_eq_facesOf (P := packed p) (A := packed (image (fun k => bit
    (sameBool (Nat.blt k (natAt p k)) (boolAt t (chordAt p k)))) (below p.length)))
    (by rw [hp.1]; omega) hlt (fun k hk => ?_) fun k hk => ?_]
  · simp only [planarShadow, forceNat_eq, count_eq, Nat.beq_eq]
    rfl
  · refine entry_packed _ _ fun a ha => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := hlt i hi
    rw [List.getD_eq_getElem _ _ hi, hp.1] at this
    omega
  · rw [entry_packed _ _ (by
      simp only [image_eq, List.mem_map]
      rintro a ⟨b, -, rfl⟩
      exact (bit_lt _).trans (by norm_num))]
    simp [image_eq, below_eq, hk, chordAt_eq, natAt_eq, boolAt_eq, sameBool_eq, blt_eq_decide]

/-- **The test for shadows.**  A shadow with one to sixteen crossings passes the test exactly when
the Gauss diagram is realizable that it gives with any choice of the upper strands. -/
theorem planarShadow_iff_isRealizable (hp : IsPairing n p) (h0 : n ≠ 0) (hn : n ≤ 16)
    (ht : t.length = n) (ho : o.length = n) :
    KernelChecker.planarShadow p t = true ↔ (circular (hp.valid_ofShadow ht ho)).IsRealizable := by
  rw [isRealizable_circular_iff, planarShadow_iff_isPlanarShadow hp hn, IsPlanarWord,
    hp.pairing_ofShadow ht ho, hp.senses_ofShadow ht ho, IsPairing.size_ofShadow ht ho]
  simp [h0, hp.valid_ofShadow ht ho]

end Published3.Links.SignedWord
