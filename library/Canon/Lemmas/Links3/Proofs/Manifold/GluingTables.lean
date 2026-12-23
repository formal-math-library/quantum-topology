import Canon.Bridge.Proofs.TuraevViro.PlainInterior
import Canon.Lemmas.Links3.Proofs.Manifold.TetrahedralGluing
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Relabel
import Canon.ThreeDIndex.PeripheralClass

/-!
# Gluings of tetrahedra given by tables

Some proofs compute with gluings of tetrahedra given by a table `Canon.GluedTetrahedra.Table`, which
lists for each face of each tetrahedron the tetrahedron across it and the map of the corners. Two
official notions are compared with these tables:

* `TetrahedralGluing` with its isomorphisms `TetrahedralGluing.IsIso`, which are the relabellings
  `Canon.GluedTetrahedra.IsRelabelling` of the tables;
* `TuraevViro.GluedTetrahedra M`, a triangulation of `M` some of whose vertices may be ideal. The
  glued space of a table leaves out the ideal corners; the official tetrahedra are cut off there,
  and the glued space of the table is `M` without the cuts.

A table is more general: its faces may stay free or be glued by a map that is not undone on the
other side. The tables that describe triangulations are those of `IsClosedTable`.

## Main definitions

* `Published3.Links.GluingTable.IsTableOf`: the table lists the gluing.

## Main results

* `Published3.Links.GluingTable.exists_isTableOf`: every finite gluing has a table.
* `Published3.Links.GluingTable.isRelabelling_iff`,
  `Published3.Links.GluingTable.exists_isRelabelling_iff`: relabellings are isomorphisms.
* `Published3.Links.GluingTable.exists_triangulation_iff`: which tables describe triangulations.
* `Published3.Links.GluingTable.exists_table`: every triangulation has a table, and its glued space.
-/

universe u v

noncomputable section

open Canon.GluedTetrahedra

namespace Published3.Links.GluingTable

/-- The table `A` lists the gluing `g` of tetrahedra with the marked corners `I`, the tetrahedra
being numbered by `e`. -/
structure IsTableOf (A : Table) {τ : Type u} (g : TetrahedralGluing τ) (I : τ → Fin 4 → Prop)
    (e : τ ≃ Fin A.length) : Prop where
  /-- The tetrahedron across a face. -/
  target_eq (t : τ) (a : Fin 4) : target A (e t) a = e (g.partner (t, a)).1
  /-- The map of the corners across a face. -/
  across_eq (t : τ) (a : Fin 4) : across A (e t) a = g.vertexMap (t, a)
  /-- The marked corners. -/
  isIdeal_iff (t : τ) (a : Fin 4) : isIdeal A (e t) a ↔ I t a

/-- Every gluing of numbered tetrahedra, with any marked corners, is listed by a table in the order
of the numbers. -/
theorem exists_isTableOf_trans {τ : Type u} {n : ℕ} (e : τ ≃ Fin n) (g : TetrahedralGluing τ)
    (I : τ → Fin 4 → Prop) :
    ∃ (A : Table) (h : n = A.length), IsTableOf A g I (e.trans (finCongr h)) := by
  classical
  let c : Fin n → Cell := fun i => Cell.mk'
    (fun a => entry (e (g.partner (e.symm i, a)).1) (g.vertexMap (e.symm i, a)))
    (([0, 1, 2, 3].map fun b : Fin 4 => if decide (I (e.symm i) b) then 2 ^ b.val else 0).sum)
  have hl : (List.ofFn c).length = n := List.length_ofFn
  have hc (t : τ) : (List.ofFn c).getD (e t) default = c (e t) := by
    simp [List.getD_eq_getElem?_getD]
  have hf (t : τ) (a : Fin 4) : ((List.ofFn c).getD (e t) default).face a =
      entry (e (g.partner (t, a)).1) (g.vertexMap (t, a)) := by
    rw [hc, Cell.face_mk', Equiv.symm_apply_apply]
  refine ⟨List.ofFn c, hl.symm, fun t a => ?_, fun t a => ?_, fun t a => ?_⟩
  · exact target_eq _ (hf t a)
  · exact across_eq _ (hf t a)
  · change ((List.ofFn c).getD (e t) default).ideal.testBit a = true ↔ _
    rw [hc, Cell.ideal_mk', testBit_maskSum, Equiv.symm_apply_apply, decide_eq_true_iff]

/-- Every gluing of finitely many tetrahedra, with any marked corners, is listed by a table. -/
theorem exists_isTableOf {τ : Type u} [Finite τ] (g : TetrahedralGluing τ)
    (I : τ → Fin 4 → Prop) : ∃ (A : Table) (e : τ ≃ Fin A.length), IsTableOf A g I e :=
  let ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin τ
  let ⟨A, _, hA⟩ := exists_isTableOf_trans e g I
  ⟨A, _, hA⟩

/-- **Relabellings.** Let the tables `A` and `B` list two gluings. A bijection `f` of the tetrahedra
with relabellings `π` of their corners is a relabelling of the tables exactly when it is an
isomorphism of the gluings, as in the official `TetrahedralGluing.IsIso`, and carries the marked
corners to the marked corners. -/
theorem isRelabelling_iff {A B : Table} {τ : Type u} {τ' : Type v} {g : TetrahedralGluing τ}
    {h : TetrahedralGluing τ'} {I : τ → Fin 4 → Prop} {J : τ' → Fin 4 → Prop}
    {e : τ ≃ Fin A.length} {e' : τ' ≃ Fin B.length} (hA : IsTableOf A g I e)
    (hB : IsTableOf B h J e') (f : τ ≃ τ') (π : τ → Equiv.Perm (Fin 4)) :
    IsRelabelling A B (e.symm.trans (f.trans e')) (fun n => π (e.symm n)) ↔
      (∀ x : τ × Fin 4, h.partner (f x.1, π x.1 x.2) =
          (f (g.partner x).1, π (g.partner x).1 (g.partner x).2) ∧
        h.vertexMap (f x.1, π x.1 x.2) = π (g.partner x).1 * g.vertexMap x * (π x.1)⁻¹) ∧
      ∀ t a, J (f t) (π t a) ↔ I t a := by
  have hE (t : τ) : (e.symm.trans (f.trans e')) (e t) = e' (f t) := by simp
  have hlt (t : τ) (a : Fin 4) : target A (e t) a < A.length := hA.target_eq t a ▸ (e _).isLt
  have hF (t : τ) (a : Fin 4) (hl : target A (e t) a < A.length) :
      (⟨target A (e t) a, hl⟩ : Fin A.length) = e (g.partner (t, a)).1 :=
    Fin.ext (hA.target_eq t a)
  constructor
  · intro H
    have h1 (t : τ) (a : Fin 4) : (h.partner (f t, π t a)).1 = f (g.partner (t, a)).1 := by
      have := H.map_target (e t) a (hlt t a)
      rw [hF, hE, hE, Equiv.symm_apply_apply, hB.target_eq] at this
      exact e'.injective (Fin.ext this)
    have h2 (t : τ) (a b : Fin 4) : h.vertexMap (f t, π t a) (π t b) =
        π (g.partner (t, a)).1 (g.vertexMap (t, a) b) := by
      have := H.map_across (e t) a (hlt t a) b
      rwa [hF, hE, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hB.across_eq,
        hA.across_eq] at this
    refine ⟨fun ⟨t, a⟩ => ⟨Prod.ext (h1 t a) ?_, Equiv.ext fun b => ?_⟩, fun t a => ?_⟩
    · rw [← h.vertexMap_self, ← g.vertexMap_self]
      exact h2 t a a
    · obtain ⟨b, rfl⟩ := (π t).surjective b
      simpa using h2 t a b
    · rw [← hA.isIdeal_iff, ← hB.isIdeal_iff, ← hE, ← H.map_ideal, Equiv.symm_apply_apply]
  · rintro ⟨H, H'⟩
    refine ⟨fun n a => ?_, fun n a hn => ?_, fun n a hn b => ?_, fun n a => ?_⟩ <;>
      obtain ⟨t, rfl⟩ := e.surjective n <;> simp only [hE, Equiv.symm_apply_apply]
    · exact iff_of_true (hB.target_eq _ _ ▸ (e' _).isLt) (hlt t a)
    · rw [hF, hE, hB.target_eq, (H (t, a)).1]
    · rw [hF, Equiv.symm_apply_apply, hB.across_eq, hA.across_eq, (H (t, a)).2]
      simp
    · rw [Bool.eq_iff_iff, hA.isIdeal_iff, hB.isIdeal_iff, H']

/-- **Relabellings of tables without marked corners.** Two gluings without marked corners are
isomorphic in the official sense exactly when the tables that list them are relabellings of each
other. -/
theorem exists_isRelabelling_iff {A B : Table} {τ : Type u} {τ' : Type v}
    {g : TetrahedralGluing τ} {h : TetrahedralGluing τ'} {e : τ ≃ Fin A.length}
    {e' : τ' ≃ Fin B.length} (hA : IsTableOf A g (fun _ _ => False) e)
    (hB : IsTableOf B h (fun _ _ => False) e') :
    (∃ E ρ, IsRelabelling A B E ρ) ↔ g.IsIso h := by
  constructor
  · rintro ⟨E, ρ, H⟩
    refine ⟨e.trans (E.trans e'.symm), ρ ∘ e, ((isRelabelling_iff hA hB _ _).1 ?_).1⟩
    convert H using 1
    · ext n
      simp
    · ext n
      simp
  · rintro ⟨f, π, H⟩
    exact ⟨_, _, (isRelabelling_iff hA hB f π).2 ⟨H, fun _ _ => Iff.rfl⟩⟩

/-- The conditions under which a table describes a triangulation: every face is glued to another
face, which is glued back by the inverse map, and glued corners are marked together. -/
def IsClosedTable (A : Table) : Prop :=
  ∀ (n : Fin A.length) (a : Fin 4), ∃ m : Fin A.length,
    target A n a = m ∧ (m, across A n a a) ≠ (n, a) ∧ target A m (across A n a a) = n ∧
      ∀ b, across A m (across A n a a) (across A n a b) = b ∧
        (b ≠ a → isIdeal A m (across A n a b) = isIdeal A n b)

/-- The gluing listed by a table whose faces are glued in pairs. -/
theorem exists_gluing {A : Table} (hA : IsClosedTable A) :
    ∃ (G : Canon.TetrahedralGluing) (e : G.Tetrahedron ≃ Fin A.length),
      IsTableOf A G.plain G.IsIdealCorner e := by
  choose m hm using hA
  have h1 (n : Fin A.length) (a : Fin 4) : target A n a = m n a := (hm n a).1
  have hp (n : Fin A.length) (a : Fin 4) : m (m n a) (across A n a a) = n :=
    Fin.ext ((h1 _ _).symm.trans (hm n a).2.2.1)
  have hb (n : Fin A.length) (a b : Fin 4) :
      across A (m n a) (across A n a a) (across A n a b) = b := ((hm n a).2.2.2 b).1
  let G : Canon.TetrahedralGluing :=
    { Tetrahedron := Fin A.length
      fintype := inferInstance
      partner := fun f => (m f.1 f.2, across A f.1 f.2 f.2)
      vertexMap := fun f =>
        { toFun := across A f.1 f.2
          invFun := across A (m f.1 f.2) (across A f.1 f.2 f.2)
          left_inv := hb f.1 f.2
          right_inv := fun b => by
            have := hb (m f.1 f.2) (across A f.1 f.2 f.2) b
            rwa [hp, hb] at this }
      partner_partner := fun f => Prod.ext (hp f.1 f.2) (hb f.1 f.2 f.2)
      partner_ne := fun f => (hm f.1 f.2).2.1
      vertexMap_opposite := fun f => rfl
      vertexMap_partner := fun f => Equiv.ext fun b => rfl
      IsIdealCorner := fun n a => isIdeal A n a
      isIdealCorner_glue := fun f b hb => by
        rw [← ((hm f.1 f.2).2.2.2 b).2 hb]
        rfl }
  exact ⟨G, Equiv.refl _, h1, fun _ _ => rfl, fun _ _ => Iff.rfl⟩

/-- **Which tables describe triangulations.** A table lists the tetrahedra, gluings and ideal
vertices of some official triangulation exactly when its faces are glued in pairs by inverse maps
and glued corners are marked together. -/
theorem exists_triangulation_iff (A : Table) :
    (∃ (M : Type) (_ : TopologicalSpace M) (T : TuraevViro.GluedTetrahedra M)
      (e : T.Tet ≃ Fin A.length), IsTableOf A T.toOtherGluing.plain T.ideal e) ↔
      IsClosedTable A := by
  constructor
  · rintro ⟨M, _, T, e, h⟩ n a
    obtain ⟨t, rfl⟩ := e.surjective n
    set g := T.toOtherGluing.plain
    have h2 : across A (e t) a a = (g.partner (t, a)).2 := by
      rw [h.across_eq, ← g.vertexMap_self]
    refine ⟨e (g.partner (t, a)).1, h.target_eq t a, fun he => ?_, ?_, fun b => ⟨?_, fun hb => ?_⟩⟩
    · rw [h2, Prod.mk.injEq, e.apply_eq_iff_eq] at he
      exact g.partner_ne (t, a) (Prod.ext he.1 he.2)
    · rw [h2, h.target_eq, Prod.mk.eta, g.partner_partner]
    · rw [h2, h.across_eq, h.across_eq, Prod.mk.eta, g.vertexMap_partner]
      simp
    · rw [Bool.eq_iff_iff, h.across_eq, h.isIdeal_iff, h.isIdeal_iff]
      exact (T.toOtherGluing.isIdealCorner_glue (t, a) b hb).symm
  · intro hA
    obtain ⟨G, e, h⟩ := exists_gluing hA
    obtain ⟨M, _, T, rfl⟩ := Gluing.exists_toOtherGluing_eq G
    exact ⟨M, _, T, e, h⟩

/-- The glued closed tetrahedra of a table are the space of the gluing that it lists. -/
theorem exists_homeomorph_closed {A : Table} {τ : Type} {g : TetrahedralGluing τ}
    {I : τ → Fin 4 → Prop} {e : τ ≃ Fin A.length} (h : IsTableOf A g I e) :
    ∃ φ : Closed A ≃ₜ g.space, ∀ t x, φ (Quot.mk _ (e t, x)) = Quot.mk _ ⟨t, x⟩ := by
  have hG (x y : Σ _ : τ, stdSimplex ℝ (Fin 4)) :
      Glue A (e x.1, x.2) (e y.1, y.2) ↔ g.Glued x y := by
    refine exists_congr fun a => and_congr_right fun _ => and_congr ?_ ?_
    · change (e y.1 : ℕ) = target A (e x.1) a ↔ _
      rw [h.target_eq, ← Fin.ext_iff, e.apply_eq_iff_eq, eq_comm]
    · change (∀ b, y.2.1 (across A (e x.1) a b) = x.2.1 b) ↔ _
      rw [h.across_eq]
      rfl
  refine ⟨
    { toFun := Quot.map (fun q => ⟨e.symm q.1, q.2⟩) fun q q' hq => (hG _ _).1 (by simpa using hq)
      invFun := Quot.map (fun x => (e x.1, x.2)) fun x y hx => (hG x y).2 hx
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun t x => ?_⟩
  · rintro ⟨q⟩
    exact congrArg (Quot.mk _) (Prod.ext (e.apply_symm_apply q.1) rfl)
  · rintro ⟨x⟩
    exact congrArg (Quot.mk _) (by simp)
  · exact continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_of_forall_cell fun i =>
        continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := e.symm i)))
  · exact continuous_quot_lift _ (continuous_quot_mk.comp
      (continuous_sigma fun t => (continuous_const (y := e t)).prodMk continuous_id))
  · exact congrArg (Quot.mk _) (by simp)

/-- **The glued space of a table.** Let the table `A` list the tetrahedra, gluings and ideal
vertices of an official triangulation `T` of `M`. The glued tetrahedra of `A` without their ideal
corners are `M` without the triangles along which the ideal vertices of `T` are cut off. -/
theorem nonempty_homeomorph_space {M : Type u} [TopologicalSpace M]
    {T : TuraevViro.GluedTetrahedra M} {A : Table} {e : T.Tet ≃ Fin A.length}
    (h : IsTableOf A T.toOtherGluing.plain T.ideal e) :
    Nonempty (Space A ≃ₜ ↥(T.truncationSurface)ᶜ) := by
  set G := T.toOtherGluing
  obtain ⟨φ, hφ⟩ := exists_homeomorph_closed h
  obtain ⟨ψ⟩ := G.nonempty_homeomorph_compl_truncationTriangles
  have h1 (x : Closed A) : x ∈ (idealSet A)ᶜ ↔ G.plain.rootHeight G.plainRoots (φ x) < 1 := by
    rw [G.plain.rootHeight_lt_one_iff, Set.mem_compl_iff]
    constructor
    · intro hx c hc hz
      exact hx ⟨e c.1, c.2, (h.isIdeal_iff _ _).2 ((G.cornerClass_mem_plainRoots_iff c).1 hc),
        φ.injective (hz.trans (hφ c.1 (corner c.2)).symm)⟩
    · rintro H ⟨n, a, hi, rfl⟩
      obtain ⟨t, rfl⟩ := e.surjective n
      exact H (t, a) ((G.cornerClass_mem_plainRoots_iff (t, a)).2 ((h.isIdeal_iff t a).1 hi))
        (hφ t (corner a))
  have h2 (x : G.GluedSpace) : x ∈ G.truncationTrianglesᶜ ↔
      (T.otherSpaceHomeomorph.symm.trans T.homeo) x ∈ T.truncationSurfaceᶜ := by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨q, rfl, a, ha, hqa⟩
      obtain ⟨⟨t, p⟩, rfl⟩ := T.otherPieces.surjective q
      exact ⟨t, a, p, ha, hqa, rfl⟩
    · rintro ⟨t, a, p, ha, hpa, hx⟩
      refine ⟨T.otherPieces ⟨t, p⟩, ?_, a, ha, hpa⟩
      exact (T.otherSpaceHomeomorph.symm.trans T.homeo).injective hx
  exact ⟨(φ.subtype h1).trans (ψ.symm.trans
    ((T.otherSpaceHomeomorph.symm.trans T.homeo).subtype h2))⟩

/-- **Triangulations and tables.** Every official triangulation `T` of a space `M` is listed by a
table, and the glued space of this table is `M` without the triangles along which the ideal
vertices of `T` are cut off. -/
theorem exists_table {M : Type u} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M) :
    ∃ (A : Table) (e : T.Tet ≃ Fin A.length), IsTableOf A T.toOtherGluing.plain T.ideal e ∧
      Nonempty (Space A ≃ₜ ↥(T.truncationSurface)ᶜ) :=
  let ⟨A, e, h⟩ := exists_isTableOf T.toOtherGluing.plain T.ideal
  ⟨A, e, h, nonempty_homeomorph_space h⟩

end Published3.Links.GluingTable

end
