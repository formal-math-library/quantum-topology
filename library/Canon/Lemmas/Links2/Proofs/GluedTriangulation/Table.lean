/-
Tables of glued tetrahedra and the official gluings of tetrahedra.
-/
import Canon.Lemmas.Checks.OrderedGluingSpace
import Canon.Lemmas.FurtherTheory.FiveTwoCollapse.Table
import Canon.Lemmas.SpineCalculus.Derived.PairedGluing
import Canon.Lemmas.Topology.TetrahedralGluing.OffRoots
import Canon.Other.Proofs.Lemmas.Topology.GluedTetrahedra.Basic
import Canon.ThreeDIndex.CuspTriangulation
import Canon.Topology.ThreeManifold.IdealTriangulation

/-!
# Tables of glued tetrahedra

The proofs describe glued tetrahedra by a table of natural numbers, `Canon.GluedTetrahedra.Table`,
with a space `Canon.GluedTetrahedra.Space`: the closed tetrahedra glued, less the corners marked as
ideal.  Officially a gluing of tetrahedra is a pairing of their sides with bijections of the
vertices, `TetrahedralGluing`, and an `OrderedGluing` when these keep the order of the vertices.

Every official gluing is listed by a table, and the tables that list one are those whose sides are
paired by mutually inverse bijections.  For these the two spaces and the removed points agree.

## Main results

* `Published2.Links.GluedTable.exists_lists_iff`: the tables that list an official gluing.
* `Published2.Links.GluedTable.lists_table`: a table for an official gluing and marked corners.
* `Published2.Links.GluedTable.closedHomeomorph`: the glued tetrahedra are the official space.
* `Published2.Links.GluedTable.spaceHomeomorph`: the space of a table with all corners marked is
  the official complement of the ideal vertices.
* `Published2.Links.GluedTable.orderedHomeomorph`: the space of the table of an ordered gluing,
  without marked corners, is the official space of that gluing.
* `Published2.Links.GluedTable.image_idealSet`: the removed points are the official vertices at
  marked corners.
* `Published2.Links.GluedTable.exists_cuspEquiv`: for a table of an ideal triangulation the removed
  points are its official cusps.
-/

noncomputable section

open Set Topology
open Canon.GluedTetrahedra (Table Cell Glue Closed Space target across isIdeal corner idealSet entry)

namespace Published2.Links.GluedTable

variable {τ : Type*} {A : Table} {g : TetrahedralGluing τ} {e : Fin A.length ≃ τ}

/-- The table `A` lists the official gluing `g`, the tetrahedra being numbered by `e`: for each side
it has the tetrahedron across it and the bijection of the vertices. -/
structure Lists (A : Table) (g : TetrahedralGluing τ) (e : Fin A.length ≃ τ) : Prop where
  /-- The tetrahedron across a side. -/
  target_eq : ∀ (t : Fin A.length) (a : Fin 4), target A t a = e.symm (g.partner (e t, a)).1
  /-- The bijection of the vertices across a side. -/
  across_eq : ∀ (t : Fin A.length) (a : Fin 4), across A t a = g.vertexMap (e t, a)

/-! ### Which tables list a gluing -/

/-- **The tables that list an official gluing** are those in which the sides of the tetrahedra are
paired, none with itself, by mutually inverse maps of the vertices. -/
theorem exists_lists_iff (A : Table) :
    (∃ g : TetrahedralGluing (Fin A.length), Lists A g (Equiv.refl _)) ↔
      ∀ (t : Fin A.length) (a : Fin 4), target A t a < A.length ∧
        (target A t a = t → across A t a a ≠ a) ∧
        target A (target A t a) (across A t a a) = t ∧
        ∀ b, across A (target A t a) (across A t a a) (across A t a b) = b := by
  constructor
  · rintro ⟨g, h⟩ t a
    have ht : target A t a = (g.partner (t, a)).1 := h.target_eq t a
    have ha : across A t a a = (g.partner (t, a)).2 :=
      (congrFun (h.across_eq t a) a).trans (g.vertexMap_self (t, a))
    have hp : g.partner ((g.partner (t, a)).1, (g.partner (t, a)).2) = (t, a) :=
      g.partner_partner (t, a)
    refine ⟨ht ▸ (g.partner (t, a)).1.isLt, fun h1 h2 => g.partner_ne (t, a) ?_, ?_, fun b => ?_⟩
    · exact Prod.ext (Fin.ext (ht.symm.trans h1)) (ha.symm.trans h2)
    · rw [ht, ha, h.target_eq]
      exact congrArg (fun p : Fin A.length × Fin 4 => (p.1 : ℕ)) hp
    · rw [ht, ha, h.across_eq, h.across_eq]
      exact (congrArg (fun s : Equiv.Perm (Fin 4) => s (g.vertexMap (t, a) b))
        (g.vertexMap_partner (t, a))).trans (Equiv.symm_apply_apply _ b)
  · intro h
    have hbij : ∀ (t : Fin A.length) (a : Fin 4), Function.Bijective (across A t a) := fun t a =>
      Finite.injective_iff_bijective.1 (Function.LeftInverse.injective (h t a).2.2.2)
    refine ⟨{ partner := fun f => (⟨target A f.1 f.2, (h f.1 f.2).1⟩, across A f.1 f.2 f.2)
              vertexMap := fun f => Equiv.ofBijective _ (hbij f.1 f.2)
              partner_partner := fun f => Prod.ext (Fin.ext (h f.1 f.2).2.2.1) ((h f.1 f.2).2.2.2 _)
              partner_ne := fun f hf => (h f.1 f.2).2.1
                (congrArg (fun p : Fin A.length × Fin 4 => (p.1 : ℕ)) hf) (congrArg Prod.snd hf)
              vertexMap_self := fun f => rfl
              vertexMap_partner := fun f => ?_ }, fun t a => rfl, fun t a => rfl⟩
    refine eq_inv_of_mul_eq_one_left (Equiv.ext fun b => ?_)
    exact (h f.1 f.2).2.2.2 b

/-- The number whose first four binary digits are given. -/
def mask (b : Fin 4 → Bool) : ℕ :=
  (b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat

theorem testBit_mask : ∀ (b : Fin 4 → Bool) (a : Fin 4), (mask b).testBit a = b a := by
  decide

/-- The table of an official gluing, with the corners in `I` marked as ideal. -/
def table {n : ℕ} (g : TetrahedralGluing (Fin n)) (I : Fin n → Fin 4 → Bool) : Table :=
  List.ofFn fun t => Cell.mk' (fun a => entry (g.partner (t, a)).1 (g.vertexMap (t, a))) (mask (I t))

/-- The tetrahedra of the table of a gluing are those of the gluing. -/
def tableEquiv {n : ℕ} (g : TetrahedralGluing (Fin n)) (I : Fin n → Fin 4 → Bool) :
    Fin (table g I).length ≃ Fin n :=
  finCongr List.length_ofFn

theorem getD_table {n : ℕ} (g : TetrahedralGluing (Fin n)) (I : Fin n → Fin 4 → Bool)
    (t : Fin (table g I).length) : (table g I).getD t default =
      Cell.mk' (fun a => entry (g.partner (tableEquiv g I t, a)).1 (g.vertexMap (tableEquiv g I t, a)))
        (mask (I (tableEquiv g I t))) := by
  rw [List.getD_eq_getElem _ _ t.isLt]
  exact List.getElem_ofFn _

/-- **Every official gluing** of finitely many tetrahedra is listed by a table. -/
theorem lists_table {n : ℕ} (g : TetrahedralGluing (Fin n)) (I : Fin n → Fin 4 → Bool) :
    Lists (table g I) g (tableEquiv g I) where
  target_eq t a := Canon.GluedTetrahedra.target_eq _ <| by
    rw [getD_table, Canon.GluedTetrahedra.Cell.face_mk']
    rfl
  across_eq t a := Canon.GluedTetrahedra.across_eq _ <| by
    rw [getD_table, Canon.GluedTetrahedra.Cell.face_mk']

/-- The marked corners of the table are the given ones. -/
theorem isIdeal_table {n : ℕ} (g : TetrahedralGluing (Fin n)) (I : Fin n → Fin 4 → Bool)
    (t : Fin (table g I).length) (a : Fin 4) :
    isIdeal (table g I) t a = I (tableEquiv g I t) a := by
  rw [isIdeal, getD_table, Canon.GluedTetrahedra.Cell.ideal_mk', testBit_mask]

/-! ### The glued space -/

/-- The table and the official gluing make the same identifications. -/
theorem Lists.glue_iff (h : Lists A g e) (p q : Fin A.length × stdSimplex ℝ (Fin 4)) :
    Glue A p q ↔ g.Glued ⟨e p.1, p.2⟩ ⟨e q.1, q.2⟩ := by
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [h.target_eq, h.across_eq, Fin.val_inj, Equiv.eq_symm_apply, eq_comm]
  rfl

/-- **The tetrahedra glued by a table are the space of the official gluing** that the table
lists. -/
def closedHomeomorph (h : Lists A g e) : Closed A ≃ₜ g.space where
  toFun := Quot.lift (fun p => Quot.mk _ ⟨e p.1, p.2⟩) fun p q hpq =>
    Quot.sound ((h.glue_iff p q).1 hpq)
  invFun := Quot.lift (fun x => Quot.mk _ (e.symm x.1, x.2)) fun x y hxy =>
    Quot.sound ((h.glue_iff _ _).2 (by simpa using hxy))
  left_inv := by
    rintro ⟨p⟩
    exact congrArg (Quot.mk _) (Prod.ext (e.symm_apply_apply p.1) rfl)
  right_inv := by rintro ⟨x⟩; simp
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_prod_of_discrete_left.2 fun t =>
      continuous_sigmaMk (σ := fun _ : τ => stdSimplex ℝ (Fin 4)) (i := e t)))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_sigma fun t => (continuous_const (y := e.symm t)).prodMk continuous_id))

/-- The homeomorphism takes each corner to the official vertex. -/
theorem closedHomeomorph_corner (h : Lists A g e) (t : Fin A.length) (a : Fin 4) :
    closedHomeomorph h (Quot.mk _ (t, corner a)) = g.vertex (e t) a :=
  rfl

/-- **The removed points** of a table are the official vertices at marked corners. -/
theorem image_idealSet (h : Lists A g e) :
    closedHomeomorph h '' idealSet A =
      {x | ∃ (t : Fin A.length) (a : Fin 4), isIdeal A t a ∧ x = g.vertex (e t) a} := by
  ext x
  constructor
  · rintro ⟨_, ⟨t, a, ha, rfl⟩, rfl⟩
    exact ⟨t, a, ha, rfl⟩
  · rintro ⟨t, a, ha, rfl⟩
    exact ⟨_, ⟨t, a, ha, rfl⟩, rfl⟩

/-- When all corners are marked, the removed points are the official ideal vertices. -/
theorem image_idealSet_eq_idealVertices (h : Lists A g e)
    (hA : ∀ (t : Fin A.length) a, isIdeal A t a) :
    closedHomeomorph h '' idealSet A = g.idealVertices := by
  rw [image_idealSet]
  ext x
  constructor
  · rintro ⟨t, a, -, rfl⟩
    exact ⟨(e t, a), rfl⟩
  · rintro ⟨⟨t, a⟩, rfl⟩
    exact ⟨e.symm t, a, hA _ _, by simp⟩

/-- **The space of a table with all corners marked** is the official complement of the ideal
vertices in the space of the gluing. -/
def spaceHomeomorph (h : Lists A g e) (hA : ∀ (t : Fin A.length) a, isIdeal A t a) :
    Space A ≃ₜ (g.idealVerticesᶜ : Set g.space) :=
  (closedHomeomorph h).subtype fun x => not_congr <| by
    rw [← image_idealSet_eq_idealVertices h hA, (closedHomeomorph h).injective.mem_set_image]

/-! ### Ordered gluings -/

/-- The pairing of an ordered gluing, with the bijections of the vertices that keep their order. -/
def orderedPairing (K : OrderedGluing) : TetrahedralGluing (Fin K.numTet) :=
  FurtherTheory.tetrahedralGluing (fun t a => K.partner (t, a)) (fun t a => K.partner_partner (t, a))
    fun t a => K.partner_ne (t, a)

/-- The table of an ordered gluing, without marked corners. -/
def orderedTable (K : OrderedGluing) : Table :=
  table (orderedPairing K) fun _ _ => false

/-- **The space of the table of an ordered gluing**, without marked corners, is the official space
of that gluing. -/
def orderedHomeomorph (K : OrderedGluing) : Space (orderedTable K) ≃ₜ K.Space :=
  have hA : idealSet (orderedTable K) = ∅ := eq_empty_of_forall_notMem fun _ ⟨t, a, ha, _⟩ =>
    Bool.false_ne_true ((isIdeal_table _ _ t a).symm.trans ha)
  have hK : Checks.OrderedGluingSpace.HasPairing K (orderedPairing K) (Equiv.refl _) :=
    fun t i => ⟨rfl, fun k => by simp [orderedPairing, FurtherTheory.tetrahedralGluing]⟩
  (Homeomorph.setCongr (by rw [hA, compl_empty])).trans <| (Homeomorph.Set.univ _).trans <|
    (closedHomeomorph (lists_table _ _)).trans (Checks.OrderedGluingSpace.spaceHomeomorph hK).symm

/-- The homeomorphism keeps the points of the tetrahedra. -/
theorem orderedHomeomorph_mk (K : OrderedGluing) (t : Fin (orderedTable K).length)
    (x : stdSimplex ℝ (Fin 4)) (hx : Quot.mk _ (t, x) ∈ (idealSet (orderedTable K))ᶜ) :
    orderedHomeomorph K ⟨Quot.mk _ (t, x), hx⟩ = K.toSpace (tableEquiv _ _ t) x :=
  rfl

/-! ### Cusps -/

variable {M : Type*} [TopologicalSpace M] {T : TuraevViro.GluedTetrahedra M}

/-- Corners matched across a side belong to one official cusp. -/
theorem cuspAt_sideGluing {s : T.Tet × Fin 4} {v : Fin 4} (hv : v ≠ s.2) :
    T.cuspAt (SpineCalculus.otherSide T s).1 (SpineCalculus.sideGluing T s v) = T.cuspAt s.1 v := by
  obtain ⟨f, rfl | rfl⟩ := SpineCalculus.exists_eq_side T s
  · exact (Quot.sound ⟨f, rfl, hv, by simp⟩).symm
  · refine Quot.sound ⟨f, by simp, fun h => hv ?_, by simp⟩
    rw [SpineCalculus.sideGluing_second, Equiv.symm_apply_eq, T.perm_apex] at h
    exact h

/-- **Two corners give the same point of the glued space exactly when they belong to the same
official cusp.** -/
theorem vertex_eq_vertex_iff (p q : T.Tet × Fin 4) :
    (SpineCalculus.pairedGluing T).vertex p.1 p.2 = (SpineCalculus.pairedGluing T).vertex q.1 q.2 ↔
      T.cuspAt p.1 p.2 = T.cuspAt q.1 q.2 := by
  rw [TetrahedralGluing.vertex_eq_vertex_iff]
  constructor
  · refine fun h => congrArg (Quot.lift (fun x : T.Tet × Fin 4 × Fin 4 => T.cuspAt x.1 x.2.1) ?_) h
    rintro x _ ⟨a, ha, -, rfl⟩
    exact (cuspAt_sideGluing (s := (x.1, a)) ha.symm).symm
  · refine fun h => congrArg (Quot.lift
      (fun x : T.Tet × Fin 4 => (SpineCalculus.pairedGluing T).cornerClass x) ?_) h
    rintro ⟨_, v⟩ _ ⟨f, rfl, hne, rfl⟩
    have h : (SpineCalculus.pairedGluing T).cornerClass
        ((SpineCalculus.otherSide T (T.side (f, false))).1,
          SpineCalculus.sideGluing T (T.side (f, false)) v) =
        (SpineCalculus.pairedGluing T).cornerClass ((T.side (f, false)).1, v) :=
      (SpineCalculus.pairedGluing T).endPair_map hne.symm hne.symm
    rw [SpineCalculus.otherSide_first, SpineCalculus.sideGluing_first] at h
    exact h.symm

variable {e : Fin A.length ≃ T.Tet}

/-- The removed points of a table of an ideal triangulation are its official cusps, a removed point
being the cusp of the corners that meet in it. -/
theorem exists_cuspEquiv (h : Lists A (SpineCalculus.pairedGluing T) e)
    (hA : ∀ (t : Fin A.length) a, isIdeal A t a) :
    ∃ f : T.Cusp ≃ idealSet A,
      ∀ (t : Fin A.length) a, (f (T.cuspAt (e t) a)).1 = Quot.mk _ (t, corner a) := by
  let F : T.Cusp → idealSet A := Quot.lift
    (fun x => ⟨Quot.mk _ (e.symm x.1, corner x.2), e.symm x.1, x.2, hA _ _, rfl⟩)
    fun x y hxy => Subtype.ext <| (closedHomeomorph h).injective <| by
      rw [closedHomeomorph_corner, closedHomeomorph_corner, e.apply_symm_apply, e.apply_symm_apply]
      exact (vertex_eq_vertex_iff x y).2 (Quot.sound hxy)
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, fun t a =>
    congrArg (fun s => Quot.mk (Glue A) (s, corner a)) (e.symm_apply_apply t)⟩
  · rintro ⟨x⟩ ⟨y⟩ hxy
    have := congrArg (fun z : idealSet A => closedHomeomorph h z.1) hxy
    refine (vertex_eq_vertex_iff x y).1 ?_
    simpa [F, closedHomeomorph_corner] using this
  · rintro ⟨_, t, a, -, rfl⟩
    exact ⟨T.cuspAt (e t) a, by simp [F, TuraevViro.GluedTetrahedra.cuspAt]⟩

end Published2.Links.GluedTable

end
