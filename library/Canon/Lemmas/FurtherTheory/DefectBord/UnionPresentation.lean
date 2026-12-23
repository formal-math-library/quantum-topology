/-
Disjoint union recognised in any presentation.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.Lemmas.DefectTQFT.Bord.Renaming
import Canon.Lemmas.DefectTQFT.Bord.Examples.Points
import Canon.Lemmas.DefectTQFT.Bord.Examples.Line

/-!
# Presentations of a disjoint union

* `DefectTQFT.FurtherTheory.unionIso`: a decorated manifold that is the union of renamings of two
  others without common vertices is isomorphic to their product.
* `DefectTQFT.FurtherTheory.unionIso_naturality`: a bordism that is such a union of two bordisms
  represents their product through these isomorphisms.
* `DefectTQFT.FurtherTheory.existsUnique_pointObj`: objects of dimension zero are the finite sets
  of signed labelled points.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace DefectTQFT.FurtherTheory

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M M' N N' P Q : DefectObj D} {r r' : ℕ → ℕ}

/-- The renaming of a disjoint union given by renamings of its two parts. -/
def joinedMap (r r' : ℕ → ℕ) (x : ℕ) : ℕ := if x % 2 = 0 then r (x / 2) else r' (x / 2)

theorem joinedMap_two_mul (r r' : ℕ → ℕ) (a : ℕ) : joinedMap r r' (2 * a) = r a := by
  simp [joinedMap]

theorem joinedMap_two_mul_add_one (r r' : ℕ → ℕ) (a : ℕ) :
    joinedMap r r' (2 * a + 1) = r' a := by
  simp [joinedMap, show (2 * a + 1) / 2 = a by omega]

theorem injOn_joinedMap (hr : Set.InjOn r M.complex.vertices)
    (hr' : Set.InjOn r' M'.complex.vertices)
    (hd : Disjoint (r '' M.complex.vertices) (r' '' M'.complex.vertices)) :
    Set.InjOn (joinedMap r r') (M ⊗ M').complex.vertices := by
  intro a ha b hb h
  rcases mem_vertices_tensor M M' a ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;>
    rcases mem_vertices_tensor M M' b hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    simp only [joinedMap_two_mul, joinedMap_two_mul_add_one] at h
  · rw [hr hx hy h]
  · exact absurd h (hd.ne_of_mem (Set.mem_image_of_mem r hx) (Set.mem_image_of_mem r' hy))
  · exact absurd h.symm (hd.ne_of_mem (Set.mem_image_of_mem r hy) (Set.mem_image_of_mem r' hx))
  · rw [hr' hx hy h]

theorem complex_joinedMap (hr : Set.InjOn r M.complex.vertices)
    (hr' : Set.InjOn r' M'.complex.vertices)
    (hd : Disjoint (r '' M.complex.vertices) (r' '' M'.complex.vertices))
    (hP : P.complex = (M.complex.map r).union (M'.complex.map r')) :
    P.complex = (M ⊗ M').complex.map (joinedMap r r') := by
  change P.complex = ((M.complex.map (2 * ·)).union (M'.complex.map (2 * · + 1))).map _
  rw [map_two_union ((injOn_joinedMap hr hr' hd).mono vertices_union.ge), hP,
    show joinedMap r r' ∘ (2 * ·) = r from funext (joinedMap_two_mul r r'),
    show joinedMap r r' ∘ (2 * · + 1) = r' from funext (joinedMap_two_mul_add_one r r')]

/-- The product is isomorphic to every union of renamings of the two manifolds without common
vertices. -/
def unionIso (hr : Set.InjOn r M.complex.vertices) (hr' : Set.InjOn r' M'.complex.vertices)
    (hd : Disjoint (r '' M.complex.vertices) (r' '' M'.complex.vertices))
    (hP : P.complex = (M.complex.map r).union (M'.complex.map r')) : M ⊗ M' ≅ P :=
  have hf := injOn_joinedMap hr hr' hd
  have hc := complex_joinedMap hr hr' hd hP
  have hv : P.complex.vertices = joinedMap r r' '' (M ⊗ M').complex.vertices := by
    rw [hc, vertices_map hf]
  DefectObj.renameIso (joinedMap r r') (Function.invFunOn (joinedMap r r') _) hf hc
    (by rw [hv]; exact Function.invFunOn_injOn_image _ _)
    (by
      rw [hc, map_map hf (Function.invFunOn_injOn_image _ _),
        StratifiedComplex.map_congr (g := id)
          (f := Function.invFunOn (joinedMap r r') (M ⊗ M').complex.vertices ∘ joinedMap r r')
          (fun v hv' => hf.leftInvOn_invFunOn hv')
          ((Function.invFunOn_injOn_image _ _).comp hf (Set.mapsTo_image _ _)),
        StratifiedComplex.map_id])
    fun v hv' => hf.leftInvOn_invFunOn hv'

/-- A bordism that is a union of renamings of two bordisms without common vertices is their
product. -/
theorem unionIso_naturality {s s' q q' : ℕ → ℕ}
    (hr : Set.InjOn r M.complex.vertices) (hr' : Set.InjOn r' M'.complex.vertices)
    (hd : Disjoint (r '' M.complex.vertices) (r' '' M'.complex.vertices))
    (hP : P.complex = (M.complex.map r).union (M'.complex.map r'))
    (hs : Set.InjOn s N.complex.vertices) (hs' : Set.InjOn s' N'.complex.vertices)
    (hds : Disjoint (s '' N.complex.vertices) (s' '' N'.complex.vertices))
    (hQ : Q.complex = (N.complex.map s).union (N'.complex.map s'))
    {W : DefectBordism M N} {W' : DefectBordism M' N'} {U : DefectBordism P Q}
    (hq : Set.InjOn q W.complex.vertices) (hq' : Set.InjOn q' W'.complex.vertices)
    (hdq : Disjoint (q '' W.complex.vertices) (q' '' W'.complex.vertices))
    (hU : U.complex = (W.complex.map q).union (W'.complex.map q'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap (r v) = q (W.inMap v))
    (hi' : ∀ v ∈ M'.complex.vertices, U.inMap (r' v) = q' (W'.inMap v))
    (ho : ∀ v ∈ N.complex.vertices, U.outMap (s v) = q (W.outMap v))
    (ho' : ∀ v ∈ N'.complex.vertices, U.outMap (s' v) = q' (W'.outMap v)) :
    (unionIso hr hr' hd hP).hom ≫ U.toHom =
      (W.toHom ⊗ₘ W'.toHom) ≫ (unionIso hs hs' hds hQ).hom :=
  DefectBordism.renameHom_comp_toHom_eq (injOn_joinedMap hr hr' hd)
    (complex_joinedMap hr hr' hd hP) (injOn_joinedMap hs hs' hds)
    (complex_joinedMap hs hs' hds hQ) hq hq' hdq hU
    (fun v hv => by rw [joinedMap_two_mul]; exact hi v hv)
    (fun v hv => by rw [joinedMap_two_mul_add_one]; exact hi' v hv)
    (fun v hv => by rw [joinedMap_two_mul]; exact ho v hv)
    (fun v hv => by rw [joinedMap_two_mul_add_one]; exact ho' v hv)

/-- In dimension one an object is exactly a finite set of points, each with a sign and a label of
top index, and every such set is one. -/
theorem existsUnique_pointObj {D : DefectData.{u} 1} (s : Finset ℕ)
    (p : s → D.Label (Fin.last 1) × ℤˣ) :
    ∃! M : DefectObj D, (∀ v, v ∈ M.complex.vertices ↔ v ∈ s) ∧ ∀ v : s,
      M.complex.label {v.1} = some ⟨Fin.last 1, (p v).1⟩ ∧ M.complex.orient {v.1} = (p v).2 := by
  obtain ⟨K, hK⟩ : ∃ K : StratifiedComplex D.Label 1, (∀ v, v ∈ K.vertices ↔ v ∈ s) ∧ ∀ v : s,
      K.label {v.1} = some ⟨Fin.last 1, (p v).1⟩ ∧ K.orient {v.1} = (p v).2 := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨StratifiedComplex.empty D.Label 1, fun v => by rw [vertices_empty]; simp,
        fun v => absurd v.2 (Finset.notMem_empty _)⟩
    · refine ⟨Witness.dots (n := 1) D.Label s
        (fun v => if h : v ∈ s then (p ⟨v, h⟩).1 else (p ⟨a, ha⟩).1)
        fun v => if h : v ∈ s then (p ⟨v, h⟩).2 else 1,
        fun v => Witness.mem_vertices_dots, fun v => ⟨?_, ?_⟩⟩
      · rw [Witness.label_dots v.2, dif_pos v.2]
      · rw [Witness.orient_dots v.2, dif_pos v.2]
  refine ⟨⟨K, fun v hv => Witness.isModelledAt_of_shift_eq (n := 1) _ hv⟩, hK,
    fun M hM => ?_⟩
  obtain ⟨X, hX⟩ := M
  have key : X = K := Witness.eq_of_points (n := 1) (fun v => ?_) fun v hv => ?_
  · subst key; rfl
  · by_cases hv : v ∈ s
    · exact (hM.2 ⟨v, hv⟩).1.trans (hK.2 ⟨v, hv⟩).1.symm
    · rw [Option.not_isSome_iff_eq_none.1 fun h => hv ((hM.1 v).1 h),
        Option.not_isSome_iff_eq_none.1 fun h => hv ((hK.1 v).1 h)]
  · have hv' := (hM.1 v).1 hv
    exact (hM.2 ⟨v, hv'⟩).2.trans (hK.2 ⟨v, hv'⟩).2.symm

end DefectTQFT.FurtherTheory

end
