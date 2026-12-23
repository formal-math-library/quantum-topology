import Canon.DefectTQFT.Bord.DefectMap
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints

/-!
# Injective changes of labels

An injective change of labels reflects isomorphisms, models and bordisms, and the functor of an
injective morphism of defect data is faithful.

* `FurtherTheory.isoOfMapLabel`: an isomorphism of relabelled complexes is one of the complexes.
* `FurtherTheory.DefectMap.exists_obj_eq`, `FurtherTheory.DefectMap.exists_bordism_eq`: objects and
  bordisms whose complexes are relabelled ones come from the data with fewer labels.
* `FurtherTheory.DefectMap.map_injective`: the functor is faithful.
-/

open Finset CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ}

section Complexes

variable {c : ℕ} {L L' : Fin (n + 1) → Type u} {f : ∀ i, L i → L' i}

/-- An injective change of labels is injective on labels with their index. -/
theorem sigmaMap_injective (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective fun x : Σ i, L i => (⟨x.1, f x.1 x.2⟩ : Σ i, L' i) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain ⟨hij, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl : i = j := hij
  exact congrArg _ (hf i (eq_of_heq h))

/-- A complex all of whose labels come from `L` is a relabelled one. -/
theorem exists_mapLabel_eq {Q : StratifiedComplex L' c}
    (hQ : ∀ s x, Q.label s = some x → ∃ y, f x.1 y = x.2) :
    ∃ P : StratifiedComplex L c, P.mapLabel f = Q := by
  classical
  let g : (Σ i, L' i) → Option (Σ i, L i) := fun x =>
    if h : ∃ y, f x.1 y = x.2 then some ⟨x.1, h.choose⟩ else none
  have hg : ∀ s, ((Q.label s).bind g).map (fun x => (⟨x.1, f x.1 x.2⟩ : Σ i, L' i)) = Q.label s :=
    fun s => by
      rcases hs : Q.label s with _ | x
      · rfl
      · have h := hQ s x hs
        simp only [g, Option.bind_some, dif_pos h, Option.map_some]
        exact congrArg some (Sigma.ext rfl (heq_of_eq h.choose_spec))
  have hsome : ∀ s, ((Q.label s).bind g).isSome = (Q.label s).isSome := fun s => by
    conv_rhs => rw [← hg s]
    exact (Option.isSome_map).symm
  refine ⟨{ label := fun s => (Q.label s).bind g
            label_empty := by rw [Q.label_empty]; rfl
            finite_faces := by simpa only [hsome] using Q.finite_faces
            isSome_of_subset := fun s t hs hts ht => by
              rw [hsome] at hs ⊢
              exact Q.isSome_of_subset hs hts ht
            card_le := fun s x hx => by
              have h := hg s
              rw [hx] at h
              exact Q.card_le h.symm
            orient := Q.orient
            orient_eq_one := fun s h => Q.orient_eq_one s fun x hx => ?_ }, ?_⟩
  · have h' := hg s
    rw [hx] at h'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h'
    exact h y (by rw [hx]; exact hy)
  · exact StratifiedComplex.ext (funext hg) rfl

variable (hf : ∀ i, Function.Injective (f i))
include hf

/-- An isomorphism of complexes with injectively changed labels is one of the complexes. -/
def isoOfMapLabel {P Q : StratifiedComplex L c} (e : Iso (P.mapLabel f) (Q.mapLabel f)) :
    Iso P Q where
  toHomeomorph := (Homeomorph.setCongr (points_mapLabel f P)).symm.trans
    (e.toHomeomorph.trans (Homeomorph.setCongr (points_mapLabel f Q)))
  isPL x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL ((Homeomorph.setCongr (points_mapLabel f P)).symm x)
    exact ⟨_, (Homeomorph.setCongr (points_mapLabel f P)).symm.continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  isPL_symm x := by
    obtain ⟨U, hU, A, hA⟩ := e.isPL_symm ((Homeomorph.setCongr (points_mapLabel f Q)).symm x)
    exact ⟨_, (Homeomorph.setCongr (points_mapLabel f Q)).symm.continuous.continuousAt hU, A,
      fun y hy => hA _ hy⟩
  labelAt_eq x := by
    have h := e.labelAt_eq ((Homeomorph.setCongr (points_mapLabel f P)).symm x)
    simp only [labelAt, support_mapLabel] at h ⊢
    exact Option.map_injective (sigmaMap_injective hf) h
  orientation_eq s t k hs ht p hsT htT hps hpt ha h0 h0' := by
    refine e.orientation_eq s t k hs ht
      (fun a => (Homeomorph.setCongr (points_mapLabel f P)).symm (p a))
      ((isTop_mapLabel f).2 hsT) ((isTop_mapLabel f).2 htT)
      (fun a => (support_mapLabel f P _).trans_subset (hps a))
      (fun a => (support_mapLabel f Q _).trans_subset (hpt a)) (fun w hw => ?_) h0 h0'
    obtain ⟨x, hx, hx'⟩ := ha w hw
    exact ⟨(Homeomorph.setCongr (points_mapLabel f P)).symm x, hx, hx'⟩

/-- Complexes are isomorphic when they are so after an injective change of labels. -/
theorem equivalent_of_mapLabel {P Q : StratifiedComplex L c}
    (h : Equivalent (P.mapLabel f) (Q.mapLabel f)) : Equivalent P Q :=
  h.map (isoOfMapLabel hf)

/-- The same relative to marked simplices. -/
theorem equivalentRel_of_mapLabel {B : Set (Finset ℕ)} {P Q : StratifiedComplex L c × (ℕ → ℕ)}
    (h : EquivalentRel B (P.1.mapLabel f, P.2) (Q.1.mapLabel f, Q.2)) : EquivalentRel B P Q := by
  obtain ⟨e, he⟩ := h
  refine ⟨isoOfMapLabel hf e, fun s hs w h0 h1 => ?_⟩
  obtain ⟨x, hx, hx'⟩ := he s hs w h0 h1
  exact ⟨Homeomorph.setCongr (points_mapLabel f P.1) x, hx, hx'⟩

/-- Models are reflected by an injective change of labels that commutes with the adjacency maps. -/
theorem isModelledAt_of_mapLabel {adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)}
    {adj' : ∀ i : Fin n, L' i.castSucc → ℤˣ → Class L' (i + 1)}
    (h : ∀ (i : Fin n) (y : L i.castSucc) (ε : ℤˣ) (S : StratifiedComplex L (i + 1)),
      Class.mk S = adj i y ε → Class.mk (S.mapLabel f) = adj' i (f _ y) ε)
    {P : StratifiedComplex L c} {v : ℕ} (hv : IsModelledAt adj' (P.mapLabel f) v) :
    IsModelledAt adj P v := by
  obtain ⟨x', o, hx', hc, h'⟩ := hv
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hx'
  refine ⟨x, o, hx, hc, ?_⟩
  rcases h' with ⟨hn, ho, he⟩ | ⟨i, y', ε, S', hxy, hS', ho, hε, h0, he⟩
  · refine Or.inl ⟨hn, ho, equivalent_of_mapLabel hf ?_⟩
    rw [← link_mapLabel, joinSphere_mapLabel]
    exact he
  · obtain ⟨j, y⟩ := x
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.1 hxy
    obtain rfl := eq_of_heq hy
    obtain ⟨S, hS⟩ : ∃ S, Class.mk S = adj i y ε := (adj i y ε).exists_rep
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS'.trans (h i y ε S hS).symm)
    obtain ⟨R, rfl⟩ : ∃ R : StratifiedComplex L (i + 1), R.mapLabel f = S' :=
      exists_mapLabel_eq fun s x hs => by
        obtain ⟨t, ht⟩ := e.exists_label_eq hs
        obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 ht
        exact ⟨z.2, rfl⟩
    refine Or.inr ⟨i, y, ε, R, rfl, (class_mk_eq_mk_iff.2 ⟨isoOfMapLabel hf e⟩).trans hS, ho, hε,
      h0, equivalent_of_mapLabel hf ?_⟩
    rw [← link_mapLabel, joinSphere_mapLabel]
    exact he

end Complexes

namespace DefectMap

variable {D D' : DefectData.{u} n} (h : DefectMap D D') (hf : ∀ i, Function.Injective (h.label i))
include hf

/-- An object whose complex is a relabelled one comes from the data `D`. -/
theorem exists_obj_eq {X' : DefectObj D'} {K : StratifiedComplex D.Label 1}
    (hK : X'.complex = K.mapLabel h.label) :
    ∃ X : DefectObj D, X.complex = K ∧ h.obj X = X' := by
  obtain ⟨K', hK'⟩ := X'
  obtain rfl : K' = K.mapLabel h.label := hK
  exact ⟨⟨K, fun v hv => isModelledAt_of_mapLabel hf h.mk_mapLabel
    (hK' v ((vertices_mapLabel h.label K).superset hv))⟩, rfl, rfl⟩

/-- A bordism whose complex is a relabelled one comes from the data `D`. -/
theorem exists_bordism_eq {X Y : DefectObj D} {W' : DefectBordism (h.obj X) (h.obj Y)}
    {K : StratifiedComplex D.Label 0} (hK : W'.complex = K.mapLabel h.label) :
    ∃ W : DefectBordism X Y, W.complex = K ∧ h.bordism W = W' := by
  obtain ⟨K', i, o, hi, ho, li, lo, hd, hm, ci, co⟩ := W'
  obtain rfl : K' = K.mapLabel h.label := hK
  have hinj := Option.map_injective (sigmaMap_injective hf)
  refine ⟨⟨K, i, o, (vertices_mapLabel h.label X.complex) ▸ hi,
    (vertices_mapLabel h.label Y.complex) ▸ ho,
    fun s hs => hinj (li s ((faces_mapLabel h.label _).superset hs)),
    fun s hs => hinj (lo s ((faces_mapLabel h.label _).superset hs)), ?_, fun v hv hvi hvo => ?_,
    fun v hv => ?_, fun v hv => ?_⟩, rfl, rfl⟩
  · rw [← vertices_mapLabel h.label X.complex, ← vertices_mapLabel h.label Y.complex]
    exact hd
  · refine isModelledAt_of_mapLabel hf h.mk_mapLabel
      (hm v ((vertices_mapLabel h.label K).superset hv) ?_ ?_)
    · rwa [← vertices_mapLabel h.label X.complex] at hvi
    · rwa [← vertices_mapLabel h.label Y.complex] at hvo
  · refine equivalentRel_of_mapLabel hf ?_
    have e := ci v ((vertices_mapLabel h.label X.complex).superset hv)
    change EquivalentRel ((X.complex.mapLabel h.label).link v).faces
      ((K.mapLabel h.label).link (i v), i)
      ((X.complex.mapLabel h.label).endCone v (-1), (· + 1)) at e
    rwa [link_mapLabel, link_mapLabel, faces_mapLabel, endCone_mapLabel] at e
  · refine equivalentRel_of_mapLabel hf ?_
    have e := co v ((vertices_mapLabel h.label Y.complex).superset hv)
    change EquivalentRel ((Y.complex.mapLabel h.label).link v).faces
      ((K.mapLabel h.label).link (o v), o) ((Y.complex.mapLabel h.label).endCone v 1, (· + 1)) at e
    rwa [link_mapLabel, link_mapLabel, faces_mapLabel, endCone_mapLabel] at e

/-- Prebordisms are isomorphic relative to the ends when they are so after an injective change of
labels. -/
theorem isoRelEnds_of_prebordism {X Y : DefectObj D} {M N : Prebordism X Y}
    (e : (h.prebordism M).IsoRelEnds (h.prebordism N)) : M.IsoRelEnds N := by
  obtain ⟨e, hi, ho⟩ := e
  refine ⟨isoOfMapLabel hf e, fun s hs w h0 h1 => ?_, fun s hs w h0 h1 => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := hi s ((faces_mapLabel h.label X.complex).superset hs) w h0 h1
    exact ⟨Homeomorph.setCongr (points_mapLabel h.label M.complex) x, hx, hx'⟩
  · obtain ⟨x, hx, hx'⟩ := ho s ((faces_mapLabel h.label Y.complex).superset hs) w h0 h1
    exact ⟨Homeomorph.setCongr (points_mapLabel h.label M.complex) x, hx, hx'⟩

/-- The functor of an injective morphism of defect data is faithful. -/
theorem map_injective {X Y : DefectObj D} :
    Function.Injective (h.functor.map : (X ⟶ Y) → (h.obj X ⟶ h.obj Y)) := by
  intro φ ψ e
  obtain ⟨M, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨N, rfl⟩ := DefectBordism.exists_toHom_eq ψ
  refine DefectBordism.toHom_eq_toHom_iff.2 (h.isoRelEnds_of_prebordism hf ?_)
  have e' : (h.bordism M).Equivalent (h.bordism N) := DefectBordism.toHom_eq_toHom_iff.1 e
  simp only [Prebordism.collared, prebordism_comp, prebordism_cylinder]
  exact e'

end DefectMap

end FurtherTheory
