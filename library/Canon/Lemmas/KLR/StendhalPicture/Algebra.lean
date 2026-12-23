import Canon.Lemmas.KLR.NoRedStrands
import Canon.Lemmas.KLR.StendhalDiagramQuotient
import Canon.Lemmas.KLR.StendhalPicture.Category
import Canon.Lemmas.KLR.StendhalPicture.Degree
import Canon.Lemmas.KLR.StendhalPicture.Violated

/-!
# The algebra of drawn Stendhal diagrams

The Stendhal diagrams drawn in the strip, up to isotopy, span an algebra whose product is stacking.
Its quotient by the local relations is the algebra `KLR.StendhalAlgebra Q lam ν`, and its quotient
by the local relations and the violated diagrams is the tensor product algebra
`KLR.TensorProductAlgebra Q lam ν`. Without red strands the local relations are those of the
Khovanov–Lauda–Rouquier algebra `KLRAlgebra Q ν`.

## Main results

* `KLR.StendhalAlgebra.exists_algEquiv_picture`,
  `KLR.TensorProductAlgebra.exists_algEquiv_picture`, `KLRAlgebra.exists_algEquiv_picture`:
  the three algebras, with their gradings, as algebras of drawn diagrams.
-/

universe u v

open CategoryTheory

noncomputable section

namespace KLR

open StendhalAlgebra (Gen)
open StendhalDiagramAlgebra (LocalRel violatedDiagrams ofDiagram isStack_genPieces toTensorProduct)

variable {I : Type u} (k : Type v) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalPicture

variable {P : StendhalPicture lam ν}

variable (lam ν) in
/-- The **algebra of drawn diagrams** with red weights `lam` and black labels `ν`: the formal
combinations of pictures up to isotopy. The product of two pictures is the first on top of the
second if the Stendhal triples fit together there, and zero otherwise. -/
abbrev DrawnAlgebra : Type (max u v) :=
  CategoryAlgebra k (PictureCat lam ν)

/-- The picture `P`, up to isotopy, as an element of the algebra of drawn diagrams. -/
def draw (P : StendhalPicture lam ν) : DrawnAlgebra k lam ν :=
  CategoryAlgebra.of k (s := (⟨P.triple 0⟩ : PictureCat lam ν)) (t := ⟨P.triple 1⟩)
    (Quot.mk _ ⟨P, rfl, rfl⟩)

variable (lam ν) in
/-- The algebra of drawn diagrams is the algebra of Stendhal diagrams. -/
def equivBlock : DrawnAlgebra k lam ν ≃ₐ[k] StendhalDiagramAlgebra.Block k lam ν :=
  (AlgEquiv.ofBijective _
    (CategoryAlgebra.map_bijective PictureCat.toStack PictureCat.toStack_obj_bijective)).trans
      (StendhalDiagramAlgebra.diagramEquiv k lam ν)

/-- A picture is the product of its crossings and dots. -/
theorem equivBlock_draw {s t : StendhalTriple lam ν} {D : StendhalDiagram lam s t}
    (h : P.Shows D) : equivBlock k lam ν (draw k P) = ofDiagram k D := by
  obtain ⟨rfl, rfl, -⟩ := id h
  refine (congrArg (StendhalDiagramAlgebra.diagramEquiv k lam ν)
    (CategoryAlgebra.map_of _ PictureCat.toStack_obj_bijective _)).trans
      ((StendhalDiagramAlgebra.diagramEquiv_of k _).trans ?_)
  exact congrArg _ h.diagram_eq

/-- A picture of a generating diagram: it has the single dot or the single crossing of `g`, or
straight strands. -/
def pictureOf (g : Gen lam ν) : StendhalPicture lam ν :=
  (exists_picture (.mk _ (isStack_genPieces g))).choose

/-- The pictures of a generating diagram are the generator. -/
theorem equivBlock_draw_gen {g : Gen lam ν} (h : P.Shows (.mk _ (isStack_genPieces g))) :
    equivBlock k lam ν (draw k P) = StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g) :=
  (equivBlock_draw k h).trans (StendhalDiagramAlgebra.mk_ι_gen k g).symm

/-- The combination of drawn diagrams that a word in the generating diagrams is: the pictures of its
letters are stacked on top of each other. -/
def drawWord : FreeAlgebra k (Gen lam ν) →ₐ[k] DrawnAlgebra k lam ν :=
  FreeAlgebra.lift k fun g => draw k (pictureOf g)

theorem equivBlock_drawWord (p : FreeAlgebra k (Gen lam ν)) :
    equivBlock k lam ν (drawWord k p) = StendhalDiagramAlgebra.mk k lam p := by
  refine AlgHom.congr_fun (φ₁ := (equivBlock k lam ν).toAlgHom.comp (drawWord k))
    (φ₂ := StendhalDiagramAlgebra.mk k lam) (FreeAlgebra.hom_ext (funext fun g => ?_)) p
  show equivBlock k lam ν (FreeAlgebra.lift k _ (FreeAlgebra.ι k g)) =
    StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g)
  rw [FreeAlgebra.lift_ι_apply]
  exact equivBlock_draw_gen k (exists_picture _).choose_spec

variable {k} (lam ν)

/-- The local relations between drawn diagrams: the differences of the two sides of the relations
of the Khovanov–Lauda–Rouquier algebra and of the relations (4.1) and (4.2) of Webster with a red
strand, at every place of a diagram, with straight strands on the left and on the right. -/
def localRelations : Set (DrawnAlgebra k lam ν) :=
  {x | ∃ p q, LocalRel Q lam p q ∧ drawWord k p - drawWord k q = x}

theorem image_localRelations : equivBlock k lam ν '' localRelations Q lam ν =
    StendhalDiagramAlgebra.localRelations Q lam ν := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, q, h, rfl⟩, rfl⟩
    exact ⟨p, q, h, by rw [map_sub, equivBlock_drawWord, equivBlock_drawWord]⟩
  · rintro ⟨p, q, h, rfl⟩
    exact ⟨_, ⟨p, q, h, rfl⟩, by rw [map_sub, equivBlock_drawWord, equivBlock_drawWord]⟩

variable (k) in
/-- The violated diagrams. -/
def violated : Set (DrawnAlgebra k lam ν) :=
  {x | ∃ P : StendhalPicture lam ν, P.IsViolated ∧ draw k P = x}

theorem image_violated : equivBlock k lam ν '' violated k lam ν = violatedDiagrams k lam ν := by
  ext x
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    obtain ⟨D, hD⟩ := P.exists_shows rfl rfl
    obtain ⟨w, hw, rfl⟩ := StendhalDiagram.exists_mk_eq D
    exact ⟨_, _, w, hw, hD.isViolated_iff.1 hP, (equivBlock_draw k hD).symm⟩
  · rintro ⟨s, t, w, hw, hv, rfl⟩
    obtain ⟨P, hP⟩ := exists_picture (.mk w hw)
    exact ⟨_, ⟨P, hP.isViolated_iff.2 hv, rfl⟩, equivBlock_draw k hP⟩

variable {lam ν} in
/-- The diagrams of degree `n` are the pictures of degree `n`. -/
theorem setOf_picture_eq {B : Type*} (f : StendhalDiagramAlgebra.Block k lam ν → B)
    (C : QuantumGroup.CartanDatum I) (n : ℤ) :
    {y | ∃ (s t : StendhalTriple lam ν) (w : List (StendhalDiagram.Piece lam ν))
      (h : StendhalDiagram.IsStack w s t),
        (w.map (StendhalDiagramAlgebra.degree C.pairing fun i => (C.d i : ℤ))).sum = n ∧
          f (ofDiagram k (.mk w h)) = y} =
      {y | ∃ P : StendhalPicture lam ν, P.degree C = n ∧
        f (equivBlock k lam ν (draw k P)) = y} := by
  ext y
  constructor
  · rintro ⟨s, t, w, hw, hn, rfl⟩
    obtain ⟨P, hP⟩ := exists_picture (.mk w hw)
    exact ⟨P, (hP.degree_eq C).trans hn, congrArg _ (equivBlock_draw k hP)⟩
  · rintro ⟨P, hn, rfl⟩
    obtain ⟨D, hD⟩ := P.exists_shows rfl rfl
    obtain ⟨w, hw, rfl⟩ := StendhalDiagram.exists_mk_eq D
    exact ⟨_, _, w, hw, (hD.degree_eq C).symm.trans hn, congrArg _ (equivBlock_draw k hD).symm⟩

end StendhalPicture

open StendhalPicture

variable {k} (lam ν)

/-- **Webster's algebra `T̃^λ`.** The algebra `StendhalAlgebra Q lam ν` is the algebra of the
Stendhal diagrams drawn in the strip, up to isotopy, modulo the local relations. The pictures of a
dot or crossing are the generator, and the elements of degree `n` are the combinations of the
pictures of degree `n`. -/
theorem StendhalAlgebra.exists_algEquiv_picture (C : QuantumGroup.CartanDatum I) :
    ∃ e : (TwoSidedIdeal.span (localRelations Q lam ν)).ringCon.Quotient ≃ₐ[k]
        StendhalAlgebra Q lam ν,
      (∀ (g : Gen lam ν) (P : StendhalPicture lam ν), P.Shows (.mk _ (isStack_genPieces g)) →
        e (RingCon.mkₐ k _ (draw k P)) = StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) ∧
      ∀ n, StendhalAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n =
        Submodule.span k {y | ∃ P : StendhalPicture lam ν, P.degree C = n ∧
          e (RingCon.mkₐ k _ (draw k P)) = y} :=
  ⟨StendhalDiagramAlgebra.quotientEquivStendhal Q (equivBlock k lam ν)
      (image_localRelations Q lam ν),
    fun _ _ h => (congrArg _ (equivBlock_draw_gen k h)).trans
      (StendhalDiagramAlgebra.toStendhal_mk k lam Q _),
    fun n => (StendhalDiagramAlgebra.stendhal_grading_eq Q lam ν _ _ n).trans
      (congrArg _ (setOf_picture_eq _ C n))⟩

/-- **Webster's tensor product algebra `T^λ`.** The algebra `TensorProductAlgebra Q lam ν` is the
algebra of the Stendhal diagrams drawn in the strip, up to isotopy, modulo the local relations and
the violated diagrams. The pictures of a dot or crossing are the generator, and the elements of
degree `n` are the combinations of the pictures of degree `n`. -/
theorem TensorProductAlgebra.exists_algEquiv_picture (C : QuantumGroup.CartanDatum I) :
    ∃ e : (TwoSidedIdeal.span (localRelations Q lam ν ∪ violated k lam ν)).ringCon.Quotient ≃ₐ[k]
        TensorProductAlgebra Q lam ν,
      (∀ (g : Gen lam ν) (P : StendhalPicture lam ν), P.Shows (.mk _ (isStack_genPieces g)) →
        e (RingCon.mkₐ k _ (draw k P)) =
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))) ∧
      ∀ n, TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n =
        Submodule.span k {y | ∃ P : StendhalPicture lam ν, P.degree C = n ∧
          e (RingCon.mkₐ k _ (draw k P)) = y} :=
  ⟨StendhalDiagramAlgebra.quotientEquivTensorProduct Q (equivBlock k lam ν)
      (image_localRelations Q lam ν) (image_violated lam ν),
    fun _ _ h => (congrArg (toTensorProduct Q lam ν) (equivBlock_draw_gen k h)).trans
      (congrArg _ (StendhalDiagramAlgebra.toStendhal_mk k lam Q _)),
    fun n => (StendhalDiagramAlgebra.tensorProduct_grading_eq Q lam ν _ _ n).trans
      (congrArg _ (setOf_picture_eq _ C n))⟩

/-- **The Khovanov–Lauda–Rouquier algebra.** The algebra `KLRAlgebra Q ν` is the algebra of the
diagrams of black strands drawn in the strip, up to isotopy, modulo the local relations. The
pictures of a dot and of a crossing are the generators, and the elements of degree `n` are the
combinations of the pictures of degree `n`. -/
theorem _root_.KLRAlgebra.exists_algEquiv_picture (lam : Fin 0 → I → ℕ)
    (C : QuantumGroup.CartanDatum I) :
    ∃ e : (TwoSidedIdeal.span (localRelations Q lam ν)).ringCon.Quotient ≃ₐ[k] KLRAlgebra Q ν,
      (∀ s : StendhalTriple lam ν, e (RingCon.mkₐ k _ (draw k (straight s))) =
        KLRAlgebra.idem Q s.seq) ∧
      (∀ a s (P : StendhalPicture lam ν),
        P.Shows (.mk [StendhalDiagram.dot a s] (StendhalDiagram.Piece.isStack trivial)) →
          e (RingCon.mkₐ k _ (draw k P)) = KLRAlgebra.dot Q a s.seq) ∧
      (∀ a s (h : StendhalDiagram.Neighbours s a) (P : StendhalPicture lam ν),
        P.Shows (.mk [StendhalDiagram.cross a s] (StendhalDiagram.Piece.isStack h)) →
          e (RingCon.mkₐ k _ (draw k P)) = KLRAlgebra.cross Q a s.seq) ∧
      ∀ n, KLRAlgebra.grading C.pairing Q ν n =
        Submodule.span k {y | ∃ P : StendhalPicture lam ν, P.degree C = n ∧
          e (RingCon.mkₐ k _ (draw k P)) = y} := by
  obtain ⟨e, he, hn⟩ := StendhalAlgebra.exists_algEquiv_picture Q lam ν C
  obtain ⟨f, h0, h1, h2, hf⟩ := StendhalAlgebra.exists_algEquiv_klrAlgebra (c := C.pairing)
    (d := fun i => (C.d i : ℤ)) Q lam ν fun i => by
      rw [QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  refine ⟨e.trans f, fun s => ?_, fun a s P h => ?_, fun a s hs P h => ?_, fun n => ?_⟩
  · exact (congrArg f (he (Sum3.in₀ s) _ (shows_straight s))).trans (h0 s)
  · exact (congrArg f (he (Sum3.in₁ (a, s)) P h)).trans (h1 a s)
  · exact (congrArg f (he (Sum3.in₂ (Sum3.in₀ ⟨(a, s), StendhalTriple.adjacent_of_neighbours hs⟩)) P
      h)).trans (h2 a s _)
  · have h : KLRAlgebra.grading C.pairing Q ν n =
        (StendhalAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n).map
          (f.toLinearEquiv : _ →ₗ[k] _) := Submodule.ext fun x => by
      rw [Submodule.mem_map_equiv, ← f.apply_symm_apply x, hf]
      simp
    rw [h, hn, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩; exact ⟨P, hP, rfl⟩
    · rintro ⟨P, hP, rfl⟩; exact ⟨_, ⟨P, hP, rfl⟩, rfl⟩

end KLR
