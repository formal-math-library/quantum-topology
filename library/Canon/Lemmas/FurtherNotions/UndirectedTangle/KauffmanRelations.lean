/-
The Kauffman tangle algebras of framed tangles and of diagrams agree.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.LocalRelations
import Canon.FurtherNotions.FramedTangleAlgebra

/-!
# The Kauffman tangle algebra by framed tangles and by diagrams

The Kauffman tangle algebra is the algebra of the framed tangles in a box up to Kauffman's local
relations.  The library presents it also by sliced diagrams up to regular isotopy.  The two algebras
are isomorphic: the class of a framed tangle goes to the class of each of its diagrams.

## Main definitions

* `FurtherNotions.FramedTangleAlgebra.diagramEquiv`: the isomorphism.

## Main results

* `FurtherNotions.FramedTangleAlgebra.diagramEquiv_mk`: its values on the framed tangles.
* `FurtherNotions.FramedTangleAlgebra.diagramEquiv_G`, `FurtherNotions.FramedTangleAlgebra.diagramEquiv_E`:
  its values on the basic tangles.
* `FurtherNotions.FramedTangleAlgebra.exists_algEquiv_diagrams`: the agreement in one statement.
-/

open Diagram Diagram.Sliced

noncomputable section

namespace FurtherNotions

variable {a b k l m n r : ℕ}

namespace UndirectedTangle

/-! ### The pieces as rows -/

/-- The two crossings as rows. -/
theorem crossing_eq_ofRows (p : Bool) :
    crossing p = ofRows [[bif p then .crossPos else .crossNeg]] (by cases p <;> decide) := by
  cases p
  · exact (ofRows_crossNeg true true _).symm
  · exact (ofRows_crossPos true true _).symm

/-- A minimum as a row. -/
theorem cup_eq_ofRows : cup = ofRows [[.min]] (by decide) :=
  (ofRows_min true _).symm

/-- A minimum on top of a maximum as two rows. -/
theorem comp_cap_cup_eq_ofRows : comp cap cup = ofRows [[.min], [.max]] (by decide) := by
  rw [cup_eq_ofRows, show cap = ofRows [[.max]] (by decide) from (ofRows_max true _).symm,
    comp_ofRows]
  rfl

/-- Two vertical strands as a row. -/
theorem strands_two_eq_ofRows : strands 2 = ofRows [[.id, .id]] (by decide) :=
  (ofRows_replicate_id (n := 2) (by decide)).symm

/-- A free loop as two rows. -/
theorem comp_cup_cap_eq_ofRows : comp cup cap = ofRows [[.max], [.min]] (by decide) := by
  rw [cup_eq_ofRows, show cap = ofRows [[.max]] (by decide) from (ofRows_max true _).symm,
    comp_ofRows]
  rfl

/-- A minimum with a crossing on top of it as two rows. -/
theorem comp_cup_crossing_eq_ofRows (p : Bool) : comp cup (crossing p) =
    ofRows [[bif p then .crossPos else .crossNeg], [.min]] (by cases p <;> decide) := by
  rw [cup_eq_ofRows, crossing_eq_ofRows, comp_ofRows]
  rfl

/-- A diagram with rows between vertical strands is a plugged tangle, for all such rows at once. -/
theorem exists_plug {u v w : List (List Elementary)} (hw : IsSliced w a b) (hne : w ≠ [])
    (h : IsSliced (KauffmanTangleAlgebra.inContext u v l r w) n n) :
    ∃ (V : UndirectedTangle n (l + (a + r))) (U : UndirectedTangle (l + (b + r)) n),
      ∀ (w' : List (List Elementary)) (hw' : IsSliced w' a b)
        (h' : IsSliced (KauffmanTangleAlgebra.inContext u v l r w') n n),
        ofRows _ h' = plug V U (ofRows w' hw') := by
  obtain ⟨i, h, hv⟩ := TangleEval.isSliced_append.1 h
  obtain ⟨j, hu, h⟩ := TangleEval.isSliced_append.1 h
  obtain ⟨rfl, rfl⟩ := TangleEval.isSliced_unique (by simpa using hne) h
    (by simpa only [add_assoc] using isSliced_padded hw l r :
      IsSliced (w.map (pad l r)) (l + (a + r)) (l + (b + r)))
  exact ⟨ofRows v hv, ofRows u hu, fun w' hw' h' => (comp_tensor_ofRows hv hu hw' h').symm⟩

end UndirectedTangle

open UndirectedTangle

namespace FramedTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-! ### From framed tangles to diagrams -/

/-- The classes of framed tangles in the algebra of diagrams, as a homomorphism of monoids. -/
def kauffmanClassHom : UndirectedTangle n n →* KauffmanTangleAlgebra R lam δ z n where
  toFun := kauffmanClass lam δ z
  map_one' := kauffmanClass_strands lam δ z
  map_mul' x y := kauffmanClass_comp lam δ z y x

/-- Kauffman's relations between framed tangles hold in the algebra of diagrams. -/
theorem lift_kauffmanClassHom_eq {x y : MonoidAlgebra R (UndirectedTangle n n)}
    (h : Rel R lam δ z n x y) :
    MonoidAlgebra.lift R _ _ (kauffmanClassHom lam δ z) x =
      MonoidAlgebra.lift R _ _ (kauffmanClassHom lam δ z) y := by
  have hf : ∀ x, MonoidAlgebra.lift R _ _ (kauffmanClassHom lam δ z)
      (MonoidAlgebra.of R (UndirectedTangle n n) x) = kauffmanClass lam δ z x :=
    fun x => MonoidAlgebra.lift_of _ _
  obtain ⟨_, _, ⟨v, u, rfl, rfl⟩ | ⟨v, u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨v, u, rfl, rfl⟩⟩ := h <;>
    simp only [Units.smul_def, map_sub, map_smul, hf]
  · rw [crossing_eq_ofRows, crossing_eq_ofRows, comp_cap_cup_eq_ofRows]
    exact kauffmanClass_skein lam δ z v u
  · rw [comp_cup_crossing_eq_ofRows, cup_eq_ofRows]
    exact kauffmanClass_curl_pos lam δ z v u
  · rw [comp_cup_crossing_eq_ofRows, cup_eq_ofRows]
    exact kauffmanClass_curl_neg lam δ z v u
  · rw [comp_cup_cap_eq_ofRows]
    exact kauffmanClass_loop lam δ z v u

/-- The map from the algebra of framed tangles to the algebra of diagrams. -/
def toDiagrams : FramedTangleAlgebra R lam δ z n →ₐ[R] KauffmanTangleAlgebra R lam δ z n :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ (kauffmanClassHom lam δ z),
    fun _ _ h => lift_kauffmanClassHom_eq lam δ z h⟩

theorem toDiagrams_mk (x : UndirectedTangle n n) :
    toDiagrams lam δ z (mk lam δ z x) = kauffmanClass lam δ z x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)

/-! ### From diagrams to framed tangles -/

/-- The framed tangles of diagrams up to regular isotopy, as a homomorphism of monoids. -/
def ofRowsHom : StripTangle n →* UndirectedTangle n n where
  toFun := Quotient.lift (fun D => ofRows D.1 D.2) fun D E h => by
    induction h with
    | rel x y h =>
      obtain ⟨u, v, L, M, l, r, hm, e, e'⟩ := h
      exact ofRows_eq_of_isFramedStep ⟨u, v, L, M, l, r, .inr hm, e, e'⟩ x.2 y.2
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  map_one' := ofRows_nil n
  map_mul' x y := Quotient.inductionOn₂ x y fun D E => (comp_ofRows E.2 D.2).symm

/-- Kauffman's relations between diagrams hold in the algebra of framed tangles. -/
theorem lift_ofRowsHom_eq {x y : MonoidAlgebra R (StripTangle n)}
    (h : KauffmanTangleAlgebra.Rel R lam δ z n x y) :
    MonoidAlgebra.lift R _ _ ((mk lam δ z).comp ofRowsHom) x =
      MonoidAlgebra.lift R _ _ ((mk lam δ z).comp ofRowsHom) y := by
  have hd : ∀ {w : List (List Elementary)} (hw : IsSliced w n n),
      MonoidAlgebra.lift R _ _ ((mk lam δ z).comp ofRowsHom) (KauffmanTangleAlgebra.diagram R hw) =
        mk lam δ z (ofRows w hw) := fun hw => MonoidAlgebra.lift_of _ _
  have hr : ∀ {x y}, Rel R lam δ z n x y → RingQuot.mkAlgHom R (Rel R lam δ z n) x =
      RingQuot.mkAlgHom R (Rel R lam δ z n) y := fun h => RingQuot.mkAlgHom_rel R h
  obtain ⟨u, v, l, r, ⟨hp, hm, he, hi, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ |
    ⟨hk, hc, rfl, rfl⟩⟩ := h
  · obtain ⟨V, U, key⟩ := exists_plug (a := 2) (b := 2) (by decide) (by simp) hp
    have h := hr ⟨_, _, .inl ⟨V, U, rfl, rfl⟩⟩
    rw [crossing_eq_ofRows, crossing_eq_ofRows, comp_cap_cup_eq_ofRows, strands_two_eq_ofRows] at h
    simp only [map_sub, map_smul, hd] at h ⊢
    rw [key _ (by decide), key _ (by decide), key _ (by decide), key _ (by decide)]
    exact h
  · obtain ⟨V, U, key⟩ := exists_plug (a := 0) (b := 2) (by decide) (by simp) hc
    have h := hr ⟨_, _, .inr (.inl ⟨V, U, .inl ⟨rfl, rfl⟩⟩)⟩
    rw [comp_cup_crossing_eq_ofRows, cup_eq_ofRows] at h
    simp only [Units.smul_def, map_smul, hd] at h ⊢
    rw [key _ (by decide), key _ (by decide)]
    exact h
  · obtain ⟨V, U, key⟩ := exists_plug (a := 0) (b := 2) (by decide) (by simp) hc
    have h := hr ⟨_, _, .inr (.inl ⟨V, U, .inr ⟨rfl, rfl⟩⟩)⟩
    rw [comp_cup_crossing_eq_ofRows, cup_eq_ofRows] at h
    simp only [Units.smul_def, map_smul, hd] at h ⊢
    rw [key _ (by decide), key _ (by decide)]
    exact h
  · obtain ⟨V, U, key⟩ := exists_plug (a := 0) (b := 0) (by decide) (by simp) hk
    have h := hr ⟨_, _, .inr (.inr ⟨V, U, rfl, rfl⟩)⟩
    rw [comp_cup_cap_eq_ofRows, ← ofRows_nil] at h
    simp only [map_smul, hd] at h ⊢
    rw [key _ (by decide), key [] rfl]
    exact h

/-- The map from the algebra of diagrams to the algebra of framed tangles. -/
def ofDiagrams : KauffmanTangleAlgebra R lam δ z n →ₐ[R] FramedTangleAlgebra R lam δ z n :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _ ((mk lam δ z).comp ofRowsHom),
    fun _ _ h => lift_ofRowsHom_eq lam δ z h⟩

theorem ofDiagrams_mk {w : List (List Elementary)} (h : IsSliced w n n) :
    ofDiagrams lam δ z (KauffmanTangleAlgebra.mk lam δ z (StripTangle.mk w h)) =
      mk lam δ z (ofRows w h) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _).trans (MonoidAlgebra.lift_of _ _)

/-- **The Kauffman tangle algebra of framed tangles is that of diagrams.** -/
def diagramEquiv : FramedTangleAlgebra R lam δ z n ≃ₐ[R] KauffmanTangleAlgebra R lam δ z n :=
  .ofAlgHom (toDiagrams lam δ z) (ofDiagrams lam δ z)
    (RingQuot.ringQuot_ext' _ _ _ <| MonoidAlgebra.algHom_ext (fun T =>
      Quotient.inductionOn T fun D => (congrArg _ (ofDiagrams_mk lam δ z D.2)).trans
        ((toDiagrams_mk lam δ z _).trans (kauffmanClass_ofRows lam δ z _ _)))
      (Subsingleton.elim _ _))
    (RingQuot.ringQuot_ext' _ _ _ <| MonoidAlgebra.algHom_ext (fun x => by
      obtain ⟨w, h, rfl⟩ := exists_ofRows x
      exact (congrArg _ ((toDiagrams_mk lam δ z _).trans (kauffmanClass_ofRows lam δ z _ _))).trans
        (ofDiagrams_mk lam δ z h)) (Subsingleton.elim _ _))

theorem diagramEquiv_mk (x : UndirectedTangle n n) :
    diagramEquiv lam δ z (mk lam δ z x) = kauffmanClass lam δ z x :=
  toDiagrams_mk lam δ z x

theorem diagramEquiv_G (i : Fin (n - 1)) :
    diagramEquiv lam δ z (G lam δ z i) = KauffmanTangleAlgebra.G lam δ z i := by
  rw [G, diagramEquiv_mk, crossing_eq_ofRows]
  exact (congrArg _ (place_ofRows (w := [[.crossPos]]) _ _
    (KauffmanTangleAlgebra.isSliced_crossPos n i))).trans (kauffmanClass_ofRows lam δ z _ _)

theorem diagramEquiv_E (i : Fin (n - 1)) :
    diagramEquiv lam δ z (E lam δ z i) = KauffmanTangleAlgebra.E lam δ z i := by
  rw [E, diagramEquiv_mk, comp_cap_cup_eq_ofRows]
  exact (congrArg _ (place_ofRows (w := [[.min], [.max]]) _ _
    (KauffmanTangleAlgebra.isSliced_min_max n i))).trans (kauffmanClass_ofRows lam δ z _ _)

/-- **Agreement with diagrams**: the algebra of framed tangles is the algebra of the tangle diagrams
up to regular isotopy and Kauffman's relations, with the same basic elements. -/
theorem exists_algEquiv_diagrams : ∃ e : FramedTangleAlgebra R lam δ z n ≃ₐ[R]
    KauffmanTangleAlgebra R lam δ z n, ∀ i, e (G lam δ z i) = KauffmanTangleAlgebra.G lam δ z i ∧
      e (E lam δ z i) = KauffmanTangleAlgebra.E lam δ z i :=
  ⟨diagramEquiv lam δ z, fun i => ⟨diagramEquiv_G lam δ z i, diagramEquiv_E lam δ z i⟩⟩

end FramedTangleAlgebra

end FurtherNotions
