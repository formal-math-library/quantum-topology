import Canon.Lemmas.Links3.Proofs.Manifold.GluingTables
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.GluingCertificate

/-!
# Gluings of ideal tetrahedra with a certificate

The proofs on the volume conjecture for small knots compute with
`VolumeConjecture.Expansion.GluingData n`: a gluing of `n` ideal tetrahedra, that is the tetrahedron
and the map of the corners across each face, with its edges, their valences, and a solution of the
gluing equations over a number field. The gluing alone is compared with the official
`TetrahedralGluing (Fin n)`.

The structure itself holds any tables. They are those of an official gluing exactly when they pass
`VolumeConjecture.Expansion.GluingData.tableTest`, the first of the tests that the proofs run. When
they pass all tests, the edges with their valences are those of the official gluing.

## Main definitions

* `Published3.Links.CertifiedGluing.IsDataOf`: the data are those of an official gluing.

## Main results

* `Published3.Links.CertifiedGluing.tableTest_iff`, `Published3.Links.CertifiedGluing.exists_data`:
  which data are those of an official gluing, and that every official gluing has data.
* `Published3.Links.CertifiedGluing.nonempty_homeomorph`: the glued ideal tetrahedra.
* `Published3.Links.CertifiedGluing.exists_cycle`,
  `Published3.Links.CertifiedGluing.bijOn_flagEdge`: the edges and their valences.
-/

noncomputable section

open TuraevViro (TetrahedronEdge tetrahedronEdge)
open VolumeConjecture.Expansion (GluingData permOf searchInverse)

namespace Published3.Links.CertifiedGluing

variable {n : ℕ} {D : GluingData n} {g : TetrahedralGluing (Fin n)}

/-- The data are those of the gluing `g`: the same faces are glued by the same maps. -/
def IsDataOf (D : GluingData n) (g : TetrahedralGluing (Fin n)) : Prop :=
  ∀ i a, g.partner (i, a) = (D.neighbour i a, D.perm i a a) ∧ g.vertexMap (i, a) = D.perm i a

/-- **The data of official gluings.** Data are those of an official gluing exactly when they pass
the test of the combinatorics. -/
theorem tableTest_iff : D.tableTest = true ↔ ∃ g, IsDataOf D g := by
  rw [GluingData.tableTest, decide_eq_true_iff]
  constructor
  · intro h
    let g : TetrahedralGluing (Fin n) :=
      { partner := fun f => (D.neighbour f.1 f.2, D.perm f.1 f.2 f.2)
        vertexMap := fun f => D.perm f.1 f.2
        partner_partner := fun f => Prod.ext (h f.1 f.2).1 (by simp [(h f.1 f.2).2.1])
        partner_ne := fun f hf => (h f.1 f.2).2.2 (Prod.ext_iff.1 hf)
        vertexMap_self := fun _ => rfl
        vertexMap_partner := fun f => (h f.1 f.2).2.1 }
    exact ⟨g, fun _ _ => ⟨rfl, rfl⟩⟩
  · rintro ⟨g, hg⟩ i a
    have h1 := g.partner_partner (i, a)
    have h2 := g.vertexMap_partner (i, a)
    rw [(hg i a).1, (hg _ _).1, Prod.mk.injEq] at h1
    rw [(hg i a).1, (hg _ _).2, (hg i a).2] at h2
    exact ⟨h1.1, h2, fun h => g.partner_ne (i, a) ((hg i a).1.trans (Prod.ext h.1 h.2))⟩

/-- **Every official gluing has data.** They may come with any edges and any certificate. -/
theorem exists_data (D : GluingData n) (g : TetrahedralGluing (Fin n)) :
    ∃ neighbour across, IsDataOf { D with neighbour := neighbour, across := across } g := by
  refine ⟨fun i a => (g.partner (i, a)).1, fun i a => g.vertexMap (i, a), fun i a => ?_⟩
  have hp (σ : Equiv.Perm (Fin 4)) : permOf σ = σ := by
    have h (b : Fin 4) : searchInverse σ (σ b) = b := by
      fin_cases b <;> simp [searchInverse]
    have h' (b : Fin 4) : σ (searchInverse σ b) = b := by
      obtain ⟨b, rfl⟩ := σ.surjective b
      rw [h]
    rw [permOf, dif_pos fun b => ⟨h b, h' b⟩]
    exact Equiv.ext fun _ => rfl
  simp only [GluingData.perm, hp, g.vertexMap_self, and_self]

/-- **The glued ideal tetrahedra.** The ideal tetrahedra glued in the proofs are the official glued
space without its vertices. -/
theorem nonempty_homeomorph (h : IsDataOf D g) (u : ℂ) :
    Nonempty (Quot (D.gluing u).Glue ≃ₜ {x : g.space // ∀ t a, x ≠ g.vertex t a}) := by
  obtain ⟨A, hl, hA⟩ := GluingTable.exists_isTableOf_trans (Equiv.refl (Fin n)) g fun _ _ => True
  obtain ⟨φ, hφ⟩ := GluingTable.exists_homeomorph_closed hA
  have hi (i : Fin n) (a : Fin 4) : Canon.GluedTetrahedra.isIdeal A i a = true := by
    simpa using hA.isIdeal_iff i a
  obtain ⟨ψ⟩ := GluingData.nonempty_homeomorph_space (D := D) (T := A) (decide_eq_true
    ⟨hl.symm, fun i a => ⟨by simpa [h i a] using hA.target_eq i a, hi i a, fun b => by
      simpa [h i a] using congrFun (hA.across_eq i a) b⟩⟩) u
  refine ⟨ψ.symm.trans (φ.subtype fun x => ?_)⟩
  constructor
  · rintro hx t a e
    exact hx ⟨finCongr hl t, a, hi t a, φ.injective (e.trans (hφ t _).symm)⟩
  · rintro hx ⟨t, a, -, rfl⟩
    exact hx (finCongr hl.symm t) a (hφ (finCongr hl.symm t) _)

/-- The edge of a tetrahedron along a flag. -/
def flagEdge (F : Canon.IdealGluing.Flag (Fin n)) : Fin n × TetrahedronEdge :=
  (F.1, tetrahedronEdge (F.2 0) (F.2 1) (F.2.injective.ne (by decide)))

/-- Flags with one edge have the same two other corners. -/
theorem sameEdge_of_flagEdge_eq {F F' : Canon.IdealGluing.Flag (Fin n)}
    (h : flagEdge F = flagEdge F') : Canon.IdealGluing.SameEdge F F' := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have key (ρ : Equiv.Perm (Fin 4)) (hρ : ρ 0 = 0 ∧ ρ 1 = 1 ∨ ρ 0 = 1 ∧ ρ 1 = 0) :
      ρ 2 = 2 ∧ ρ 3 = 3 ∨ ρ 2 = 3 ∧ ρ 3 = 2 := by
    revert ρ
    decide
  refine ⟨h1, ?_⟩
  simpa [Equiv.symm_apply_eq] using key (F'.2⁻¹ * F.2) (by
    simpa [Equiv.symm_apply_eq] using Sym2.eq_iff.1 (congrArg Subtype.val h2))

theorem edgeGlued_symm {x y : Fin n × TetrahedronEdge} (h : g.EdgeGlued x y) :
    g.EdgeGlued y x := by
  obtain ⟨a, ha, h1, h2⟩ := h
  have h3 : (y.1, g.vertexMap (x.1, a) a) = g.partner (x.1, a) :=
    Prod.ext h1.symm (g.vertexMap_self (x.1, a))
  refine ⟨g.vertexMap (x.1, a) a, ?_, ?_, ?_⟩
  · simpa [h2, Sym2.mem_map] using ha
  · rw [h3, g.partner_partner]
  · rw [h3, g.vertexMap_partner, h2, Sym2.map_map]
    simp

theorem edgeGlued_nextFlag (h : IsDataOf D g) (F : Canon.IdealGluing.Flag (Fin n)) :
    g.EdgeGlued (flagEdge F) (flagEdge (D.nextFlag F)) := by
  refine ⟨F.2 3, ?_, ?_, ?_⟩ <;>
    simp [flagEdge, tetrahedronEdge, GluingData.nextFlag, h F.1 (F.2 3),
      Equiv.swap_apply_of_ne_of_ne]

/-- The edges glued to the edge of a flag are those of the next flag and of the flag before. -/
theorem eq_flagEdge_of_edgeGlued (h : IsDataOf D g) {F F' : Canon.IdealGluing.Flag (Fin n)}
    (hF : F = D.nextFlag F') {y : Fin n × TetrahedronEdge} (hy : g.EdgeGlued (flagEdge F) y) :
    y = flagEdge (D.nextFlag F) ∨ y = flagEdge F' := by
  obtain ⟨a, ha, h1, h2⟩ := hy
  obtain ⟨b, rfl⟩ := F.2.surjective a
  have hb : b = 3 ∨ b = 2 := by
    simp only [flagEdge, tetrahedronEdge, Sym2.mem_iff, F.2.injective.eq_iff] at ha
    omega
  refine hb.imp ?_ ?_
  · rintro rfl
    refine Prod.ext ?_ (Subtype.ext (h2.trans ?_))
    · simpa [flagEdge, GluingData.nextFlag, h F.1 (F.2 3)] using h1.symm
    · simp [flagEdge, tetrahedronEdge, h F.1 (F.2 3), GluingData.nextFlag,
        Equiv.swap_apply_of_ne_of_ne]
  · rintro rfl
    subst hF
    have h3 : ((D.nextFlag F').1, (D.nextFlag F').2 2) = g.partner (F'.1, F'.2 3) := by
      simp [h F'.1 (F'.2 3), GluingData.nextFlag]
    simp only [flagEdge] at h1 h2
    rw [h3, g.partner_partner] at h1
    rw [h3, g.vertexMap_partner] at h2
    refine Prod.ext h1.symm (Subtype.ext (h2.trans ?_))
    simp [flagEdge, tetrahedronEdge, h F'.1 (F'.2 3), GluingData.nextFlag,
      Equiv.swap_apply_of_ne_of_ne]

theorem mk_flagEdge (h : IsDataOf D g) (c : Fin n × Fin 4 × Fin 4 × ℕ) (t : ℕ) :
    Quot.mk g.EdgeGlued (flagEdge (D.edgeFlag c t)) =
      Quot.mk g.EdgeGlued (flagEdge (D.edgeFlag c 0)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih, GluingData.edgeFlag, Function.iterate_succ_apply']
    exact (Quot.sound (edgeGlued_nextFlag h _)).symm

/-- **Edges.** Every edge of the official gluing has a cycle. -/
theorem exists_cycle (hD : D.IsValid) (h : IsDataOf D g) (e : g.Edge) :
    ∃ c ∈ D.cycles, e = Quot.mk g.EdgeGlued (flagEdge (D.edgeFlag c 0)) := by
  obtain ⟨⟨i, ⟨p, hp⟩⟩, rfl⟩ := Quot.exists_rep e
  induction p with | _ k l
  obtain ⟨c, hc, t, -, h1, h2⟩ :=
    (of_decide_eq_true (Bool.and_eq_true _ _ ▸ hD.cycles).2 i k l).resolve_left hp
  refine ⟨c, hc, ?_⟩
  rw [← mk_flagEdge h c t]
  refine congrArg _ (Prod.ext h1.symm (Subtype.ext ?_))
  exact (Sym2.eq_iff.2 h2).symm

/-- **Valences.** The cycle of an edge runs once through each edge of a tetrahedron that the
official gluing glues to it. So its length is the valence of the edge. -/
theorem bijOn_flagEdge (hD : D.IsValid) (h : IsDataOf D g) {c : Fin n × Fin 4 × Fin 4 × ℕ}
    (hc : c ∈ D.cycles) :
    Set.BijOn (fun t => flagEdge (D.edgeFlag c t)) (Set.Iio c.2.2.2)
      {x | Quot.mk g.EdgeGlued x = Quot.mk g.EdgeGlued (flagEdge (D.edgeFlag c 0))} := by
  have ht := List.all_eq_true.1 (Bool.and_eq_true _ _ ▸ hD.cycles).1 c hc
  simp only [GluingData.edgeTest, Bool.and_eq_true] at ht
  obtain ⟨hm, hclose, hdist⟩ := of_decide_eq_true ht.1.1.1
  set m := c.2.2.2
  set S := (fun t => flagEdge (D.edgeFlag c t)) '' Set.Iio m
  have hsucc (t : ℕ) : D.edgeFlag c (t + 1) = D.nextFlag (D.edgeFlag c t) :=
    Function.iterate_succ_apply' _ _ _
  have hnext (t : ℕ) (ht : t < m) : ∃ s < m, D.edgeFlag c s = D.nextFlag (D.edgeFlag c t) := by
    rcases (Nat.succ_le_of_lt ht).lt_or_eq with h | h
    · exact ⟨t + 1, h, hsucc t⟩
    · exact ⟨0, hm, by rw [← hsucc, ← hclose, ← h]⟩
  have hprev (t : ℕ) (ht : t < m) : ∃ s < m, D.edgeFlag c t = D.nextFlag (D.edgeFlag c s) := by
    rcases t with _ | t
    · exact ⟨m - 1, by omega, by rw [← hsucc, Nat.sub_add_cancel hm, hclose]⟩
    · exact ⟨t, by omega, hsucc t⟩
  have hglue (x y : Fin n × TetrahedronEdge) (hxy : g.EdgeGlued x y) (hx : x ∈ S) : y ∈ S := by
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨s, hs, he⟩ := hprev t ht
    obtain ⟨r, hr, hr'⟩ := hnext t ht
    rcases eq_flagEdge_of_edgeGlued h he hxy with rfl | rfl
    · exact ⟨r, hr, congrArg flagEdge hr'⟩
    · exact ⟨s, hs, rfl⟩
  refine ⟨fun t _ => mk_flagEdge h c t, fun s hs t ht hst => ?_, fun x hx => ?_⟩
  · rcases lt_trichotomy s t with hlt | rfl | hlt
    · exact (hdist t ht s hlt (sameEdge_of_flagEdge_eq hst)).elim
    · rfl
    · exact (hdist s hs t hlt (sameEdge_of_flagEdge_eq hst.symm)).elim
  · exact (congrArg (Quot.lift (· ∈ S) fun a b hab => propext
      ⟨hglue a b hab, hglue b a (edgeGlued_symm hab)⟩) hx).mpr ⟨0, hm, rfl⟩

end Published3.Links.CertifiedGluing

end
