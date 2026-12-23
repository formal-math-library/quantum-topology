/-
Flags of the dual cellulation with common entries.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualFlags
import Canon.Lemmas.LatticeConjectures.CraneYetter.LocalConnect
import Canon.Lemmas.LatticeConjectures.CraneYetter.PieceGeometry

/-!
# Flags of the dual cellulation with common entries

Flags of the cellulation dual to glued tetrahedra that have the same entries in a set are joined
by changes of the other entries. Inside one tetrahedron this is the statement of the tables. From
one tetrahedron to another the simplex of the largest common entry is in every triangle that is
crossed on the way, and on such a triangle there is a flag with the common entries.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.changeSetoid_of_agree`
-/

namespace LatticeConjectures.DualCellulation

open CombinatorialMapB SimplexGluing

/-- On the leg across a face that contains the entries in a set of a flag there is a flag with
the same entries. -/
theorem exists_localAgree_on_face {pos s : Bool} {S : Set (Fin 4)} {p : LocalFlag} {j : Fin 4}
    (h0 : 0 ∉ S) (h1 : 1 ∈ S → j ∉ flagSupport pos s p) (h2 : 2 ∈ S → j ∉ flagPair pos s p)
    (h3 : 3 ∈ S → j ≠ flagCorner pos s p) :
    ∃ q : LocalFlag, flagFace pos (isOut pos j) q = some j ∧
      LocalAgree pos S (s, p) (isOut pos j, q) := by
  obtain ⟨-, hpc, hpm⟩ := flagPair_subset pos s p
  by_cases e1 : 1 ∈ S
  · have hj : flagFace pos s p = some j := by
      have hnot := h1 e1
      rcases hf : flagFace pos s p with - | i
      · simp [flagSupport, hf] at hnot
      · simp only [flagSupport, hf, Option.elim_some, Finset.mem_erase, ne_eq, Finset.mem_univ,
          and_true, Decidable.not_not] at hnot
        rw [hnot]
    obtain rfl : isOut pos j = s := (flagFace_mem _ _ _ _ hj).1
    exact ⟨p, hj, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨a, b, ha, hb, hab, hpair, hcorner⟩ : ∃ a b, a ≠ j ∧ b ≠ j ∧ a ≠ b ∧
      (2 ∈ S → flagPair pos s p = {a, b}) ∧ (3 ∈ S → flagCorner pos s p = a) := by
    by_cases e2 : 2 ∈ S
    · obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 hpc
      have hj := h2 e2
      rw [he] at hj hpm ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj hpm
      rcases hpm with hc | hc
      · exact ⟨a, b, Ne.symm hj.1, Ne.symm hj.2, hab, fun _ => rfl, fun _ => hc⟩
      · exact ⟨b, a, Ne.symm hj.2, Ne.symm hj.1, hab.symm, fun _ => Finset.pair_comm _ _,
          fun _ => hc⟩
    · obtain ⟨a, ha, hc⟩ : ∃ a, a ≠ j ∧ (3 ∈ S → flagCorner pos s p = a) := by
        by_cases e3 : 3 ∈ S
        · exact ⟨_, (h3 e3).symm, fun _ => rfl⟩
        · obtain ⟨a, ha⟩ := exists_ne j
          exact ⟨a, ha, fun h => absurd h e3⟩
      obtain ⟨b, hab, hb⟩ := (by decide : ∀ a j : Fin 4, ∃ b, a ≠ b ∧ b ≠ j) a j
      exact ⟨a, b, ha, hb, hab, fun h => absurd h e2, hc⟩
  obtain ⟨q, hqs, hqp, hqc⟩ := exists_flag_corners pos (isOut pos j) a b (some j) hab
    (fun e => ha (Option.some.inj e).symm) (fun e => hb (Option.some.inj e).symm) nofun
    (fun i e => Option.some.inj e ▸ rfl)
  exact ⟨q, face_eq_of_elim_eq _ _ hqs, fun h => absurd h h0, fun h => absurd h e1,
    fun h => (hpair h).trans hqp.symm,
    fun h => (hcorner h).trans hqc.symm⟩

namespace Gluing

universe u v w x

variable {Tet : Type u} {Tri : Type v} {Q : Type w} {G : Gluing Tet Tri Q} [Finite Tet]
  [DecidableEq Tet] {V : Type x} [DecidableEq V] {vert : Tet → Fin 4 → V} {S : Set (Fin 4)}

/-- Agreement is transitive. -/
theorem Agree.trans {f g h : G.dualCurves.Flag} (h₁ : G.Agree vert S f g)
    (h₂ : G.Agree vert S g h) : G.Agree vert S f h :=
  ⟨fun hi => (h₁.1 hi).trans (h₂.1 hi), fun hi => (h₁.2.1 hi).trans (h₂.2.1 hi),
    fun hi => (h₁.2.2.1 hi).trans (h₂.2.2.1 hi), fun hi => (h₁.2.2.2 hi).trans (h₂.2.2.2 hi)⟩

/-- Agreement is symmetric. -/
theorem Agree.symm {f g : G.dualCurves.Flag} (h : G.Agree vert S f g) : G.Agree vert S g f :=
  ⟨fun hi => (h.1 hi).symm, fun hi => (h.2.1 hi).symm, fun hi => (h.2.2.1 hi).symm,
    fun hi => (h.2.2.2 hi).symm⟩

/-- Changes of the other entries keep the entries in a set. -/
theorem agree_of_changeSetoid (hr : G.IsRealisation vert) {f g : G.dualCurves.Flag}
    (h : changeSetoid G.dualCurves.change Sᶜ f g) : G.Agree vert S f g := by
  induction h with
  | rel a b hab =>
    obtain ⟨i, hi, rfl⟩ := hab
    have hne : ∀ j ∈ S, j ≠ i := fun j hj e => hi (e ▸ hj)
    obtain ⟨h0, h1, h2, h3⟩ := (G.agree_change hr i a).symm
    exact ⟨fun h => h0 (hne _ h), fun h => h1 (hne _ h), fun h => h2 (hne _ h),
      fun h => h3 (hne _ h)⟩
  | refl a => exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Flags at one tetrahedron that agree are joined. -/
theorem changeSetoid_of_agree_tet (hr : G.IsRealisation vert) {f g : G.dualCurves.Flag}
    (hσ : (G.flagEquiv f).1.1 = (G.flagEquiv g).1.1) (h : G.Agree vert S f g) :
    changeSetoid G.dualCurves.change Sᶜ f g := by
  rw [← G.flagAt_flagEquiv f, ← G.flagAt_flagEquiv g, ← hσ] at h ⊢
  exact G.changeSetoid_flagAt (changeSetoid_of_localAgree _ S
    ((G.agree_flagAt_iff vert hr _ S _ _).1 h))

/-- A flag that agrees on a triangle has a joined flag in the tetrahedron across it. -/
theorem exists_changeSetoid_across (hr : G.IsRealisation vert) (h0 : 0 ∈ Sᶜ)
    {f : G.dualCurves.Flag} {σ σ' : Tet} {j j' : Fin 4} (hσ : (G.flagEquiv f).1.1 = σ)
    (hface : G.face σ j = G.face σ' j')
    (ht1 : 1 ∈ S → G.cellSupport vert f ⊆ (Finset.univ.erase j).image (vert σ))
    (ht2 : 2 ∈ S → G.cellPair vert f ⊆ (Finset.univ.erase j).image (vert σ))
    (ht3 : 3 ∈ S → G.cellVertex vert f ∈ (Finset.univ.erase j).image (vert σ)) :
    ∃ g, (G.flagEquiv g).1.1 = σ' ∧ changeSetoid G.dualCurves.change Sᶜ f g := by
  by_cases hne : σ = σ'
  · exact ⟨f, hσ.trans hne, (changeSetoid _ _).refl' f⟩
  generalize hy : G.flagEquiv f = y at hσ
  obtain ⟨⟨σ₀, s⟩, p⟩ := y
  obtain rfl : σ₀ = σ := hσ
  have hmem : ∀ a, vert σ₀ a ∈ (Finset.univ.erase j).image (vert σ₀) ↔ a ≠ j := fun a => by
    simp [(hr.injective σ₀).eq_iff]
  -- a flag on the triangle with the same entries
  obtain ⟨q, hq, hagree⟩ := exists_localAgree_on_face (pos := G.pos σ₀) (p := p) (j := j) h0
    (fun h hj => (hmem j).1
      (ht1 h (by rw [cellSupport, hy]; exact Finset.mem_image_of_mem _ hj)) rfl)
    (fun h hj => (hmem j).1
      (ht2 h (by rw [cellPair, hy]; exact Finset.mem_image_of_mem _ hj)) rfl)
    (fun h => ((hmem _).1 (by have := ht3 h; rwa [cellVertex, hy] at this)).symm)
  let f₁ := G.flagAt σ₀ (isOut (G.pos σ₀) j, q)
  have hf₁ : G.flagEquiv f₁ = ((σ₀, isOut (G.pos σ₀) j), q) := G.flagEquiv.apply_symm_apply _
  have hjoin : changeSetoid G.dualCurves.change Sᶜ f f₁ := by
    have hf : f = G.flagAt σ₀ (s, p) := by rw [flagAt, ← hy, Equiv.symm_apply_apply]
    rw [hf]
    exact G.changeSetoid_flagAt (changeSetoid_of_localAgree _ S hagree)
  have hk : q.1.1.1 ≠ 0 := fun h => by simp [flagFace, h] at hq
  have hleg : legFace (G.pos σ₀) (isOut (G.pos σ₀) j) q.1.1.1 = j := by
    simpa [flagFace, hk] using hq
  obtain ⟨σ₁, g', he, hk', -, -, hf⟩ :=
    G.exists_flagEquiv_otherEnd_leg f₁ (by rw [hf₁]; exact hk)
  rw [hf₁] at he hf
  dsimp only at he hf
  rw [hleg, hface] at hf
  have hout' : isOut (G.pos σ') j' = !isOut (G.pos σ₀) j :=
    Bool.eq_not.2 fun e => hne (congrArg Prod.fst
      (G.bijective_face.1 (a₁ := (σ₀, j)) (a₂ := (σ', j')) (Prod.ext hface e.symm)))
  have hσ₁ : σ' = σ₁ := congrArg Prod.fst (G.bijective_face.1 (a₁ := (σ', j'))
    (a₂ := (σ₁, legFace (G.pos σ₁) (!isOut (G.pos σ₀) j) g'.1.1.1))
    (Prod.ext hf (hout'.trans (isOut_legFace _ _ _ hk').symm)))
  exact ⟨G.dualCurves.change 0 f₁, (congrArg (fun z => z.1.1) he).trans hσ₁.symm,
    (changeSetoid _ _).trans' hjoin (changeSetoid_change _ h0 f₁)⟩

/-- **Flags that agree are joined.** Flags that agree in the entries of a non-empty set are
joined by changes of the other entries. -/
theorem changeSetoid_of_agree (hr : G.IsRealisation vert) (hS : S.Nonempty)
    {f g : G.dualCurves.Flag} (h : G.Agree vert S f g) :
    changeSetoid G.dualCurves.change Sᶜ f g := by
  classical
  by_cases h0 : 0 ∈ S
  · exact changeSetoid_of_agree_tet hr (congrArg Prod.fst (h.1 h0)) h
  -- the simplex of the largest entry
  let t : G.dualCurves.Flag → Finset V := fun x =>
    if 1 ∈ S then G.cellSupport vert x else
      if 2 ∈ S then G.cellPair vert x else {G.cellVertex vert x}
  have ht : ∀ x, t x ⊆ Finset.univ.image (vert (G.flagEquiv x).1.1) := fun x => by
    simp only [t]
    split_ifs
    · exact Finset.image_mono _ (Finset.subset_univ _)
    · exact Finset.image_mono _ (Finset.subset_univ _)
    · simp [cellVertex]
  have hsub : ∀ x (A : Finset V), t x ⊆ A →
      (1 ∈ S → G.cellSupport vert x ⊆ A) ∧ (2 ∈ S → G.cellPair vert x ⊆ A) ∧
        (3 ∈ S → G.cellVertex vert x ∈ A) := by
    intro x A hA
    obtain ⟨hps, -, hc⟩ := flagPair_subset (G.pos (G.flagEquiv x).1.1) (G.flagEquiv x).1.2
      (G.flagEquiv x).2
    have hps' : G.cellPair vert x ⊆ G.cellSupport vert x := Finset.image_mono _ hps
    have hc' : G.cellVertex vert x ∈ G.cellPair vert x := Finset.mem_image_of_mem _ hc
    simp only [t] at hA
    split_ifs at hA with h1 h2
    · exact ⟨fun _ => hA, fun _ => hps'.trans hA, fun _ => hA (hps' hc')⟩
    · exact ⟨fun e => absurd e h1, fun _ => hA, fun _ => hA hc'⟩
    · exact ⟨fun e => absurd e h1, fun e => absurd e h2,
        fun _ => hA (Finset.mem_singleton_self _)⟩
  have htne : (t f).Nonempty := by
    obtain ⟨hps, -, hc⟩ := flagPair_subset (G.pos (G.flagEquiv f).1.1) (G.flagEquiv f).1.2
      (G.flagEquiv f).2
    simp only [t]
    split_ifs
    · exact ⟨_, Finset.mem_image_of_mem _ (hps hc)⟩
    · exact ⟨_, Finset.mem_image_of_mem _ hc⟩
    · exact Finset.singleton_nonempty _
  have heq : ∀ x, G.Agree vert S f x → t x = t f := fun x hx => by
    simp only [t]
    split_ifs with h1 h2
    · exact (hx.2.1 h1).symm
    · exact (hx.2.2.1 h2).symm
    · have h3 : 3 ∈ S := by
        obtain ⟨i, hi⟩ := hS
        fin_cases i
        exacts [absurd hi h0, absurd hi h1, absurd hi h2, hi]
      rw [hx.2.2.2 h3]
  let χ : Tet → Prop := fun σ =>
    ∃ x, (G.flagEquiv x).1.1 = σ ∧ changeSetoid G.dualCurves.change Sᶜ f x
  have key := hr.star (t f) χ htne (fun σ σ' j j' he hsub' ⟨x, hx, hfx⟩ => by
    have hxt : t x ⊆ (Finset.univ.erase j).image (vert σ) := by
      rw [heq x (agree_of_changeSetoid hr hfx)]
      exact hsub'
    obtain ⟨h1, h2, h3⟩ := hsub x _ hxt
    obtain ⟨g', hg', hxg⟩ := exists_changeSetoid_across hr h0 hx he h1 h2 h3
    exact ⟨g', hg', (changeSetoid _ _).trans' hfx hxg⟩)
    _ _ (ht f) (heq g h ▸ ht g) ⟨f, rfl, (changeSetoid _ _).refl' f⟩
  obtain ⟨x, hx, hfx⟩ := key
  exact (changeSetoid _ _).trans' hfx
    (changeSetoid_of_agree_tet hr hx ((agree_of_changeSetoid hr hfx).symm.trans h))

end Gluing

end LatticeConjectures.DualCellulation
