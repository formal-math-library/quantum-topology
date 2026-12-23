import Canon.Lemmas.DouglasReutter.Locality.Choices
import Canon.Lemmas.Links2.DouglasReutter.FaceRoles
import Canon.Lemmas.Links2.DouglasReutter.Relative
import Canon.Published2.DouglasReutter.Weight

/-!
# The weights of the simplices in the two forms of the state sum

The official `Published2.DouglasReutter.weight` of a simplex in the state sum of Douglas and Reutter
is computed from a state and from vectors at the tetrahedra.  In the proof that the state sum is
local, it is computed from labels of the simplices, which are taken from a finite palette; the label
of a tetrahedron contains the number of a basis vector.

## Main results

* `Published2.Links.LocalStateSum.weight_vertex`, `Published2.Links.LocalStateSum.edgeWeight_inl`,
  `Published2.Links.LocalStateSum.triWeight_ofTri`: the weights of vertices, edges and triangles.
* `Published2.Links.LocalStateSum.weight_support`: the weights of all simplices of a complex under
  the labels of a state.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open DouglasReutter DouglasReutter.Locality
open Published2.DouglasReutter (OrdSimplex posBasis dualVector faceAt orderSign)

universe w' w v u u₁

namespace Published2.Links.LocalStateSum

variable {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The vertices of a set that are listed in increasing order. -/
theorem orderEmbOfFin_eq {n : ℕ} {v : Fin n → V} (hv : StrictMono v) {s : Finset V}
    (hs : s = Finset.univ.image v) (hc : s.card = n) (i : Fin n) : s.orderEmbOfFin hc i = v i := by
  subst hs
  exact (congrFun (Finset.orderEmbOfFin_unique hc
    (fun i => Finset.mem_image_of_mem v (Finset.mem_univ i)) hv) i).symm

/-- Omitting one vertex of a list of distinct vertices. -/
theorem erase_image {n : ℕ} {v : Fin (n + 1) → V} (hv : StrictMono v) (i : Fin (n + 1)) :
    (Finset.univ.image v).erase (v i) = Finset.univ.image (v ∘ i.succAbove) := by
  rw [← Finset.image_image, ← Finset.image_erase hv.injective]
  congr 1
  ext j
  simp

section Faces

/-- The vertices of a tetrahedron are increasing. -/
theorem strictMono_tetrahedron (κ : K.OrdTetrahedron) : StrictMono κ.toFun :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [κ.2.1, κ.2.2.1, κ.2.2.2.1]

/-- The faces of a 4-simplex, omitting its vertices in increasing order. -/
theorem erase_fourSimplex (μ : K.OrdFourSimplex) {s : Finset V}
    (hs : s = (OrdSimplex.fourSimplex μ).support) (h5 : s.card = 5) (i : Fin 5) :
    s.erase (s.orderEmbOfFin h5 i) = (OrdSimplex.tetrahedron (faceAt μ i)).support := by
  rw [Published2.DouglasReutter.support_fourSimplex] at hs
  rw [orderEmbOfFin_eq (Published2.DouglasReutter.strictMono_toFun μ) hs, hs,
    erase_image (Published2.DouglasReutter.strictMono_toFun μ),
    Published2.DouglasReutter.support_tetrahedron]
  exact congrArg (Finset.univ.image ·)
    (funext fun l => (Published2.DouglasReutter.toFun_faceAt μ i l).symm)

/-- The faces of a tetrahedron, omitting its vertices in increasing order. -/
theorem erase_tetrahedron (κ : K.OrdTetrahedron) {s : Finset V}
    (hs : s = (OrdSimplex.tetrahedron κ).support) (h4 : s.card = 4) (i : Fin 4) :
    s.erase (s.orderEmbOfFin h4 i) =
      (OrdSimplex.triangle (![κ.face0, κ.face1, κ.face2, κ.face3] i)).support := by
  rw [Published2.DouglasReutter.support_tetrahedron] at hs
  rw [orderEmbOfFin_eq (strictMono_tetrahedron κ) hs, hs, erase_image (strictMono_tetrahedron κ)]
  ext x
  fin_cases i <;> simp [Fin.exists_fin_succ, OrdSimplex.support, OrdTetrahedron.toFun,
    OrdTetrahedron.face0, OrdTetrahedron.face1, OrdTetrahedron.face2, OrdTetrahedron.face3,
    eq_comm, Fin.succAbove]

/-- The vertices of a triangle are increasing. -/
theorem strictMono_triangle (t : K.OrdTriangle) : StrictMono ![t.1.1, t.1.2.1, t.1.2.2] :=
  Fin.strictMono_iff_lt_succ.2 fun i => by
    fin_cases i
    exacts [t.2.1, t.2.2.1]

/-- The set of vertices of a triangle. -/
theorem support_triangle (t : K.OrdTriangle) :
    (OrdSimplex.triangle t).support = Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] := by
  ext x
  simp [OrdSimplex.support, Fin.exists_fin_succ, eq_comm]

/-- A triangle has three vertices. -/
theorem card_support_triangle (t : K.OrdTriangle) : (OrdSimplex.triangle t).support.card = 3 := by
  rw [support_triangle, Finset.card_image_of_injective _ (strictMono_triangle t).injective]
  rfl

end Faces

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] {ρ : Palette M}

/-- The objects and 1-morphisms of a state belong to a palette. -/
structure UsesPalette (Γ : State M K) (ρ : Palette M) : Prop where
  obj (e) : Γ.obj e ∈ ρ.obj
  hom (t) : Γ.hom t ∈ ρ.hom _ _ _

variable {Γ : State M K}

/-- The objects and 1-morphisms of a state on one tetrahedron. -/
def tetLabel (hΓ : UsesPalette Γ ρ) (κ : K.OrdTetrahedron) : TetLabel ρ :=
  ⟨Γ.obj κ.face3.edge2, Γ.obj κ.face3.edge0, Γ.obj κ.face0.edge0, Γ.obj κ.face3.edge1,
    Γ.obj κ.face0.edge1, Γ.obj κ.face1.edge1, ⟨Γ.hom κ.face3, hΓ.hom κ.face3⟩,
    ⟨Γ.hom κ.face1, hΓ.hom κ.face1⟩, ⟨Γ.hom κ.face0, hΓ.hom κ.face0⟩,
    ⟨Γ.hom κ.face2, hΓ.hom κ.face2⟩⟩

/-- The objects and 1-morphisms of a state on one 4-simplex. -/
def pentLabel (hΓ : UsesPalette Γ ρ) (ξ : K.OrdFourSimplex) : PentLabel ρ :=
  ⟨Γ.obj ξ.face4.face3.edge2, Γ.obj ξ.face4.face3.edge1, Γ.obj ξ.face4.face2.edge1,
    Γ.obj ξ.face2.face2.edge1, Γ.obj ξ.face4.face3.edge0, Γ.obj ξ.face4.face0.edge1,
    Γ.obj ξ.face0.face2.edge1, Γ.obj ξ.face4.face0.edge0, Γ.obj ξ.face0.face0.edge1,
    Γ.obj ξ.face0.face0.edge0, ⟨Γ.hom ξ.face4.face3, hΓ.hom ξ.face4.face3⟩,
    ⟨Γ.hom ξ.face4.face2, hΓ.hom ξ.face4.face2⟩, ⟨Γ.hom ξ.face2.face2, hΓ.hom ξ.face2.face2⟩,
    ⟨Γ.hom ξ.face4.face1, hΓ.hom ξ.face4.face1⟩, ⟨Γ.hom ξ.face3.face1, hΓ.hom ξ.face3.face1⟩,
    ⟨Γ.hom ξ.face1.face1, hΓ.hom ξ.face1.face1⟩, ⟨Γ.hom ξ.face4.face0, hΓ.hom ξ.face4.face0⟩,
    ⟨Γ.hom ξ.face0.face2, hΓ.hom ξ.face0.face2⟩, ⟨Γ.hom ξ.face0.face1, hΓ.hom ξ.face0.face1⟩,
    ⟨Γ.hom ξ.face0.face0, hΓ.hom ξ.face0.face0⟩⟩

/-- The labelling `f` of the simplices is that of the state `Γ`, with the `c κ`-th basis vector at
the tetrahedron `κ`. -/
structure IsLabelling (hΓ : UsesPalette Γ ρ)
    (c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))) (f : Finset V → Label ρ k) : Prop where
  edge (e : K.OrdEdge) : f (OrdSimplex.edge e).support = .inl ⟨Γ.obj e, hΓ.obj e⟩
  triangle (t : K.OrdTriangle) : f (OrdSimplex.triangle t).support = .ofTri ⟨Γ.hom t, hΓ.hom t⟩
  tetrahedron (κ : K.OrdTetrahedron) :
    f (OrdSimplex.tetrahedron κ).support = .ofTet (tetLabel hΓ κ) (c κ)

variable [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  (oK : K.realization.Orientation 4) {hΓ : UsesPalette Γ ρ}
  {c : ∀ κ, Fin (Module.finrank k (Γ.AssocSpace true κ))} {f : Finset V → Label ρ k}

/-- The official weight of a vertex is `DouglasReutter.Locality.vertexWeight`, for every state. -/
theorem weight_vertex (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ)
    (v : K.vertices) :
    Published2.DouglasReutter.weight h S oK Γ x y (.vertex v) = vertexWeight (B := B) :=
  rfl

/-- The official weight of an edge is `DouglasReutter.Locality.edgeWeight` of the object that a
state puts on it, for every set of objects that contains this object.  For other labels the weight
of the proofs is zero. -/
theorem edgeWeight_inl (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ)
    (e : K.OrdEdge) (he : Γ.obj e ∈ ρ.obj) {E : Set B} (hE : Γ.obj e ∈ E) :
    edgeWeight h S E (.inl ⟨Γ.obj e, he⟩ : Label ρ k) =
      Published2.DouglasReutter.weight h S oK Γ x y (.edge e) :=
  if_pos hE

/-- The official weight of a triangle is `DouglasReutter.Locality.triWeight` of the 1-morphism that
a state puts on it, for every set of 1-morphisms that contains it and for labels `a`, `b`, `c` of
the edges that are the objects of the state.  For other labels the weight of the proofs is zero. -/
theorem triWeight_ofTri (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ)
    (t : K.OrdTriangle) (ht : Γ.hom t ∈ ρ.hom _ _ _) {T : ∀ A X Y : B, Set (M.tensorObj A X ⟶ Y)}
    (hT : Γ.hom t ∈ T _ _ _) {a b c : Label ρ k} (ha : IsObj a (Γ.obj t.edge2))
    (hb : IsObj b (Γ.obj t.edge0)) (hc : IsObj c (Γ.obj t.edge1)) :
    triWeight h S T a b c (.ofTri ⟨Γ.hom t, ht⟩) =
      Published2.DouglasReutter.weight h S oK Γ x y (.triangle t) :=
  if_pos ⟨ha, hb, hc, hT⟩

/-- The weight of a 4-simplex. -/
theorem pentWeight_eq_weight (ξ : K.OrdFourSimplex) {b : Bool}
    (hb : b = true ↔ orderSign oK ξ = 1) :
    pentWeight h S b (fun i => .ofTet (tetLabel hΓ (faceAt ξ i)) (c (faceAt ξ i))) =
      Published2.DouglasReutter.weight h S oK Γ (fun κ => posBasis h Γ κ (c κ))
        (fun κ => dualVector h S Γ κ (c κ)) (.fourSimplex ξ) := by
  refine (pentWeight_eq h S b (pentLabel hΓ ξ) (c ξ.face0) (c ξ.face1) (c ξ.face2) (c ξ.face3)
    (c ξ.face4) ?_).trans ?_
  · funext i
    fin_cases i <;> rfl
  · cases b with
    | true => exact (if_pos (hb.1 rfl)).symm
    | false => exact (if_neg fun h1 => Bool.false_ne_true (hb.2 h1)).symm

variable {R : Choice ρ V} {σ : Finset V → ℤˣ}

/-- **The weights of the two forms of the state sum agree**: for every state `Γ` of a complex, with
the number `c κ` of a basis vector at every tetrahedron `κ`, the weight of a simplex under the
labels of `Γ` and `c` is the official weight of this simplex, on the chosen vectors of the bases and
their dual vectors.  The labels of `Γ` must be among those that the edges and triangles may carry,
and the signs `σ` of the 4-simplices are those of the orientation. -/
theorem weight_support (hf : IsLabelling hΓ c f)
    (hobj : ∀ e, Γ.obj e ∈ R.obj (OrdSimplex.edge e).support)
    (hhom : ∀ t, Γ.hom t ∈ R.hom (OrdSimplex.triangle t).support _ _ _)
    (hσ : ∀ ξ, σ (OrdSimplex.fourSimplex ξ).support = 1 ↔ orderSign oK ξ = 1) (s : OrdSimplex K) :
    weight h S R σ f s.support =
      Published2.DouglasReutter.weight h S oK Γ (fun κ => posBasis h Γ κ (c κ))
        (fun κ => dualVector h S Γ κ (c κ)) s := by
  cases s with
  | vertex v => exact if_pos (Finset.card_singleton _)
  | edge e =>
    have h2 : (OrdSimplex.edge e).support.card = 2 := Finset.card_pair e.2.1.ne
    rw [weight, if_neg (by omega), if_pos h2, hf.edge]
    exact edgeWeight_inl h S oK _ _ e _ (hobj e)
  | triangle t =>
    have h3 := card_support_triangle t
    rw [weight, if_neg (by omega), if_neg (by omega), dif_pos h3]
    simp only [orderEmbOfFin_eq (strictMono_triangle t) (support_triangle t), hf.triangle]
    have he : ∀ e : K.OrdEdge, IsObj (f (OrdSimplex.edge e).support) (Γ.obj e) := fun e => by
      rw [hf.edge]
      rfl
    exact triWeight_ofTri h S oK _ _ t _ (hhom t) (he t.edge2) (he t.edge0) (he t.edge1)
  | tetrahedron κ =>
    have h4 := Published2.DouglasReutter.card_support_tetrahedron κ
    rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos h4]
    simp only [erase_tetrahedron κ rfl, hf.tetrahedron, hf.triangle]
    exact if_pos ⟨rfl, rfl, rfl, rfl⟩
  | fourSimplex ξ =>
    have h5 := Published2.DouglasReutter.card_support_fourSimplex ξ
    rw [weight, if_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos h5]
    simp only [erase_fourSimplex ξ rfl, hf.tetrahedron]
    exact pentWeight_eq_weight h S oK ξ (by rw [decide_eq_true_iff, hσ])

end Published2.Links.LocalStateSum
