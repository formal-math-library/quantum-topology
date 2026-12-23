/-
The boundary cycles of a fat graph and the faces of a graph in the sphere.
-/
import Canon.Lemmas.Links2.Proofs.FatGraph.RibbonGraph
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Count

/-!
# The faces of a graph in the sphere

A finite graph in the 2-sphere is a fat graph: the darts are the same, and the rotation of a fat
graph is clockwise. The official face `Surface.EmbeddedSphereGraph.face d` beside a dart is a
component of the complement of the graph; the face `Surface.FatGraph.face d` of the proofs is the
boundary cycle on the left of the dart. Two darts of a connected graph lie beside the same component
exactly when they have the same boundary cycle. A face of a graph with several components has one
boundary cycle at each component that it touches.

## Main definitions

* `Published2.Links.FatGraph.ofSphereGraph`: a graph in the sphere as a fat graph.

## Main results

* `Published2.Links.FatGraph.face_eq_face_iff_and`: for all finite graphs, the boundary cycles of
  two darts agree exactly when the faces beside them do and an edge path joins the darts.
* `Published2.Links.FatGraph.face_eq_face_iff_of_connected`: the case of a connected graph.
* `Published2.Links.FatGraph.exists_face_equiv`: the boundary cycles of a connected graph correspond
  to its faces.
-/

noncomputable section

open Surface

namespace Published2.Links.FatGraph

variable {V : Type*} {D : Type} [Finite D] (G : EmbeddedSphereGraph V D)

/-- A finite graph in the sphere as a fat graph: the same darts and edges, with the clockwise
rotation. No vertex is marked. -/
def ofSphereGraph : Surface.FatGraph where
  Dart := D
  σ := G.rotation.symm
  τ := G.flip
  τ_τ := G.flip_flip
  τ_ne := G.flip_ne
  marked := ∅
  σ_mem_marked _ := Iff.rfl

/-- The step along the boundary cycles is the official face-tracing permutation. -/
theorem nextPerm_ofSphereGraph : (ofSphereGraph G).nextPerm = G.faceStep :=
  Equiv.ext fun _ => rfl

/-- Two darts have the same boundary cycle exactly when the face-tracing permutation leads from one
to the other. -/
theorem face_ofSphereGraph_eq_iff (d e : D) :
    (ofSphereGraph G).face d = (ofSphereGraph G).face e ↔ G.faceStep.SameCycle d e := by
  rw [← nextPerm_ofSphereGraph]
  exact Quotient.eq

/-- Darts on one boundary cycle are joined by an edge path. -/
theorem exists_isWalk_of_sameCycle {d e : D} (h : G.faceStep.SameCycle d e) :
    ∃ l, (ofSphereGraph G).IsWalk d l e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact ⟨[], Surface.FatGraph.isWalk_refl _⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ⟨_, hl.append ((Surface.FatGraph.isWalk_singleton _).congr_end
      (Surface.FatGraph.sameVertex_σ _))⟩

/-- Darts at one vertex of the fat graph start at one vertex of the graph in the sphere. -/
theorem sameVertex_iff (d e : D) : (ofSphereGraph G).SameVertex d e ↔ G.base d = G.base e := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := G.rotation.symm) h
    clear h
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [ih, pow_succ', Equiv.Perm.mul_apply]
      exact (G.base_symm _).symm
  · intro h
    exact Equiv.Perm.sameCycle_inv.2 (G.sameCycle_of_base_eq h)

/-- Two darts that are joined by an edge path and lie beside one face are on one boundary cycle. -/
theorem sameCycle_of_isWalk [Finite V] {d e : D} {l : List D} (hl : (ofSphereGraph G).IsWalk d l e)
    (hde : G.face d = G.face e) : G.faceStep.SameCycle d e := by
  -- the vertices of the component of the graph
  let P : V → Prop := fun v => ∃ x, G.base x = v ∧ ∃ l, (ofSphereGraph G).IsWalk d l x
  have hPbase : ∀ {x}, P (G.base x) → ∃ l, (ofSphereGraph G).IsWalk d l x := fun ⟨y, hy, l, hl⟩ =>
    ⟨l, hl.congr_end ((sameVertex_iff G _ _).2 hy)⟩
  have hP : ∀ a, P (G.base a) → P (G.base (G.flip a)) := fun a ha => by
    obtain ⟨l, hl⟩ := hPbase ha
    exact ⟨G.flip a, rfl, _, hl.append
      (Surface.FatGraph.isWalk_singleton (G := ofSphereGraph G) a)⟩
  have hd : P (G.base d) := ⟨d, rfl, [], Surface.FatGraph.isWalk_refl _⟩
  have he : P (G.base e) := ⟨e, rfl, l, hl⟩
  set H := G.restrict P hP
  have : Nonempty {v // P v} := ⟨⟨_, hd⟩⟩
  have hbase : Function.Surjective H.base := by
    rintro ⟨_, x, rfl, hx⟩
    exact ⟨⟨x, x, rfl, hx⟩, rfl⟩
  have hconn : ∀ r : Setoid {a // P (G.base a)}, (∀ x, r x (H.rotation.symm x)) →
      (∀ x, r x (H.flip x)) → ∀ x y, r x y := by
    intro r hrot hflip
    have hsame : ∀ {a b : {a // P (G.base a)}}, G.base a = G.base b → r a b := fun {a b} hab => by
      refine Equiv.Perm.sameCycle_setoid_le (τ := H.rotation) (fun x => r.symm ?_)
        (H.sameCycle_of_base_eq (Subtype.ext hab))
      simpa using hrot (H.rotation x)
    have key : ∀ (l : List D) (u v : {a // P (G.base a)}),
        (ofSphereGraph G).IsWalk u.1 l v.1 → r u v := by
      intro l
      induction l with
      | nil => exact fun u v h => hsame ((sameVertex_iff G _ _).1 h)
      | cons a l ih =>
        rintro u v ⟨h, h'⟩
        have hua := (sameVertex_iff G _ _).1 h
        have ha : P (G.base a) := hua ▸ u.2
        exact r.trans (hsame (b := ⟨a, ha⟩) hua)
          (r.trans (hflip ⟨a, ha⟩) (ih (H.flip ⟨a, ha⟩) v h'))
    have h0 : ∀ x, r ⟨d, hd⟩ x := fun x => by
      obtain ⟨l, hl⟩ := hPbase x.2
      exact key l _ x hl
    exact fun x y => r.trans (r.symm (h0 x)) (h0 y)
  have hface : H.face ⟨d, hd⟩ = H.face ⟨e, he⟩ := by
    have h1 := G.face_subset_restrict (hP := hP) ⟨d, hd⟩
      (G.face_eq d ▸ mem_connectedComponentIn (G.midSector_notMem d))
    have h2 := G.face_subset_restrict (hP := hP) ⟨e, he⟩
      (hde ▸ G.face_eq d ▸ mem_connectedComponentIn (G.midSector_notMem d))
    rw [H.face_eq_of_mem h1, H.face_eq_of_mem h2]
  obtain ⟨n, hn⟩ := (H.sameCycle_of_connected hbase hconn hface).exists_nat_pow_eq
  have hval : ∀ (k : ℕ) (b : {b // P (G.base b)}),
      ((H.faceStep ^ k) b : D) = (G.faceStep ^ k) b := fun k b => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      rfl
  exact ⟨n, by rw [zpow_natCast, ← hval n ⟨d, hd⟩, hn]⟩

/-- Darts on one boundary cycle lie beside one face. -/
theorem face_eq_of_sameCycle [Finite V] {d e : D} (h : G.faceStep.SameCycle d e) :
    G.face d = G.face e := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, G.face_faceStep, ih]

/-- **The boundary cycles of a graph in the sphere**: two darts of a finite graph have the same face
in the sense of the proofs, the same boundary cycle, exactly when they have the same official face
and an edge path joins them. -/
theorem face_eq_face_iff_and [Finite V] (d e : D) :
    (ofSphereGraph G).face d = (ofSphereGraph G).face e ↔
      G.face d = G.face e ∧ ∃ l, (ofSphereGraph G).IsWalk d l e := by
  rw [face_ofSphereGraph_eq_iff]
  exact ⟨fun h => ⟨face_eq_of_sameCycle G h, exists_isWalk_of_sameCycle G h⟩,
    fun ⟨h, _, hl⟩ => sameCycle_of_isWalk G hl h⟩

/-- **The two notions of a face agree for connected graphs**: two darts of a finite connected graph
in the sphere have the same boundary cycle exactly when the official faces beside them are equal. -/
theorem face_eq_face_iff_of_connected [Finite V] (hG : (ofSphereGraph G).IsConnected) (d e : D) :
    (ofSphereGraph G).face d = (ofSphereGraph G).face e ↔ G.face d = G.face e :=
  (face_eq_face_iff_and G d e).trans (and_iff_left (hG.2 d e))

/-- The boundary cycles of a finite connected graph in the sphere correspond to its faces, the
boundary cycle of a dart to the component of the complement beside the dart. -/
theorem exists_face_equiv [Finite V] (hG : (ofSphereGraph G).IsConnected)
    (hbase : Function.Surjective G.base) :
    ∃ φ : (ofSphereGraph G).Face ≃ G.faces,
      ∀ d : D, (φ ((ofSphereGraph G).face d) : Set _) = G.face d := by
  have : Nonempty V := hG.1.map G.base
  let φ : (ofSphereGraph G).Face → G.faces := Quotient.lift
    (fun d : D => ⟨G.face d, G.face_mem_faces d⟩) fun a b hab =>
      Subtype.ext ((face_eq_face_iff_of_connected G hG a b).1 (Quotient.sound hab))
  refine ⟨Equiv.ofBijective φ ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨d⟩ ⟨e⟩ h
    exact (face_eq_face_iff_of_connected G hG d e).2 (congrArg Subtype.val h)
  · rintro ⟨_, x, hx, rfl⟩
    obtain ⟨d, hd⟩ := G.exists_face_eq hbase hx
    exact ⟨(ofSphereGraph G).face d, Subtype.ext hd.symm⟩

end Published2.Links.FatGraph
