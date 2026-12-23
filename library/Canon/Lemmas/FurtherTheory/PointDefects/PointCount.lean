import Canon.Lemmas.DefectTQFT.Bord.Absorb
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.FurtherTheory.PointDefects.Fill

/-!
# The number of points of a morphism

The points of a decorated bordism are its strata of dimension zero.  Equivalent bordisms have as
many points, so a morphism has a number of points.  It is additive under gluing and disjoint union.

* `FurtherTheory.pointNumber φ`: the number of points of a morphism.
* `FurtherTheory.pointNumber_comp`, `FurtherTheory.pointNumber_tensorHom`: it is additive.
* `FurtherTheory.pointNumber_of_isIso`: an isomorphism has no points.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory

section Complex

variable {n c : ℕ} {L : Fin (n + 2) → Type u} {P : StratifiedComplex L c}

/-- The vertices in strata of index zero. -/
def pointSet (P : StratifiedComplex L c) : Set ℕ :=
  {v | ∃ x, P.label {v} = some ⟨0, x⟩}

theorem finite_pointSet (P : StratifiedComplex L c) : (pointSet P).Finite :=
  P.finite_vertices.subset fun _ ⟨_, hx⟩ => mem_faces.2 (hx ▸ rfl)

/-- A stratum of index zero consists of vertices, and the shift is zero. -/
theorem exists_eq_singleton {s : Finset ℕ} {x : L 0} (h : P.label s = some ⟨0, x⟩) :
    c = 0 ∧ ∃ v, s = {v} := by
  have h1 := P.card_le h
  have h2 := (nonempty_of_mem_faces (P := P) (s := s) (mem_faces.2 (h ▸ rfl))).card_pos
  rw [Fin.val_zero] at h1
  exact ⟨by omega, card_eq_one.1 (by omega)⟩

/-- The points of a renamed complex. -/
theorem pointSet_map {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) :
    pointSet (P.map f) = f '' pointSet P := by
  ext t
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, hs, hst⟩ := exists_of_mem_faces_map (P := P) (f := f) (t := {t})
      (mem_faces.2 (hx ▸ rfl))
    rw [← hst, label_map_image hf (subset_vertexFinset hs)] at hx
    obtain ⟨-, v, rfl⟩ := exists_eq_singleton hx
    exact ⟨v, ⟨x, hx⟩, singleton_injective (by rw [← hst, image_singleton])⟩
  · rintro ⟨v, ⟨x, hx⟩, rfl⟩
    have hv : {v} ∈ P.faces := mem_faces.2 (hx ▸ rfl)
    exact ⟨x, by rw [← image_singleton, label_map_image hf (subset_vertexFinset hv), hx]⟩

/-- Isomorphic complexes have as many points. -/
theorem ncard_pointSet_eq {P Q : StratifiedComplex L 0} (e : Iso P Q) :
    (pointSet P).ncard = (pointSet Q).ncard := by
  choose φ hφ hinj hsurj _ using fun x : L 0 => e.exists_point_map (x := ⟨0, x⟩) rfl
  refine Set.ncard_congr (fun a ha => φ ha.choose a) (fun a ha => ⟨_, hφ _ a ha.choose_spec⟩)
    (fun a b ha hb hab => ?_) fun b ⟨x, hx⟩ => ?_
  · have h := hφ _ a ha.choose_spec
    rw [hab, hφ _ b hb.choose_spec] at h
    have h' : hb.choose = ha.choose := by simpa using h
    exact hinj _ a b ha.choose_spec (h' ▸ hb.choose_spec) (h' ▸ hab)
  · obtain ⟨a, ha, rfl⟩ := hsurj x b hx
    have ha' : a ∈ pointSet P := ⟨x, ha⟩
    have h : x = ha'.choose := by simpa using ha.symm.trans ha'.choose_spec
    exact ⟨a, ha', congrArg (φ · a) h.symm⟩

end Complex

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {M M' N N' O : DefectObj E}

theorem pointSet_prism (M : StratifiedComplex E.Label 1) : pointSet (prism M) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hx⟩ =>
    one_ne_zero (exists_eq_singleton (label_prism hx).2).1

/-- The points of a composite. -/
theorem pointCount_comp (W : DefectBordism M N) (V : DefectBordism N O) :
    pointCount (W.comp V) = pointCount W + pointCount V := by
  have h : pointSet (W.comp V).complex =
      (3 * ·) '' pointSet W.complex ∪ (3 * · + 2) '' pointSet V.complex := by
    ext t
    constructor
    · rintro ⟨x, hx⟩
      rcases exists_label_of_union hx with h | h
      · rcases exists_label_of_union h with h | h
        · exact .inl ((pointSet_map (injOn_three _)).subset ⟨x, h⟩)
        · have h' := (pointSet_map (injOn_collarMap W.hasEnds V.hasEnds)).subset ⟨x, h⟩
          rw [pointSet_prism, Set.image_empty] at h'
          exact h'.elim
      · exact .inr ((pointSet_map (injOn_three_add_two _)).subset ⟨x, h⟩)
    · rintro (⟨v, ⟨x, hx⟩, rfl⟩ | ⟨v, ⟨x, hx⟩, rfl⟩)
      · exact ⟨x, (label_comp_left W.hasEnds V.hasEnds (s := {v})
          (mem_faces.2 (hx ▸ rfl))).trans hx⟩
      · exact ⟨x, (label_comp_right W.hasEnds V.hasEnds (s := {v})
          (mem_faces.2 (hx ▸ rfl))).trans hx⟩
  show (pointSet (W.comp V).complex).ncard =
    (pointSet W.complex).ncard + (pointSet V.complex).ncard
  rw [h, Set.ncard_union_eq _ ((finite_pointSet _).image _) ((finite_pointSet _).image _),
    Set.ncard_image_of_injective _ fun a b (h : 3 * a = 3 * b) => by omega,
    Set.ncard_image_of_injective _ fun a b (h : 3 * a + 2 = 3 * b + 2) => by omega]
  exact Set.disjoint_left.2 fun _ ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
    have h : 3 * b + 2 = 3 * a := hb.trans ha.symm
    omega

/-- The points of a disjoint union. -/
theorem pointCount_tensor (W : DefectBordism M N) (V : DefectBordism M' N') :
    pointCount (W.tensor V) = pointCount W + pointCount V := by
  have h : pointSet (W.tensor V).complex =
      (2 * ·) '' pointSet W.complex ∪ (2 * · + 1) '' pointSet V.complex := by
    rw [← pointSet_map (injOn_two_mul _), ← pointSet_map (injOn_two_mul_add_one _)]
    ext t
    constructor
    · rintro ⟨x, hx⟩
      exact (exists_label_of_union hx).imp (fun h => ⟨x, h⟩) fun h => ⟨x, h⟩
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
      · exact ⟨x, ((Sub.union_left _ _).label_eq _ (mem_faces.2 (hx ▸ rfl))).trans hx⟩
      · exact ⟨x, ((Sub.union_right_of_disjoint (disjoint_map_two _ _)).label_eq _
          (mem_faces.2 (hx ▸ rfl))).trans hx⟩
  show (pointSet (W.tensor V).complex).ncard =
    (pointSet W.complex).ncard + (pointSet V.complex).ncard
  rw [h, Set.ncard_union_eq _ ((finite_pointSet _).image _) ((finite_pointSet _).image _),
    Set.ncard_image_of_injective _ fun a b (h : 2 * a = 2 * b) => by omega,
    Set.ncard_image_of_injective _ fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega]
  exact Set.disjoint_left.2 fun _ ⟨a, _, ha⟩ ⟨b, _, hb⟩ => by
    have h : 2 * b + 1 = 2 * a := hb.trans ha.symm
    omega

/-- Equivalent bordisms have as many points. -/
theorem pointCount_eq_of_toHom_eq {W V : DefectBordism M N} (h : W.toHom = V.toHom) :
    pointCount W = pointCount V := by
  obtain ⟨e, -, -⟩ := DefectBordism.equivalent_iff_isoRelEnds.1
    (DefectBordism.toHom_eq_toHom_iff.1 h)
  exact ncard_pointSet_eq e

/-- The number of points of a morphism. -/
def pointNumber (φ : M ⟶ N) : ℕ :=
  Quotient.lift pointCount (fun _ _ h => pointCount_eq_of_toHom_eq (Quotient.sound h)) φ

theorem pointNumber_id (M : DefectObj E) : pointNumber (𝟙 M) = 0 := by
  show (pointSet (prism M.complex)).ncard = 0
  rw [pointSet_prism, Set.ncard_empty]

theorem pointNumber_comp (φ : M ⟶ N) (ψ : N ⟶ O) :
    pointNumber (φ ≫ ψ) = pointNumber φ + pointNumber ψ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ
  exact pointCount_comp W V

theorem pointNumber_tensorHom (φ : M ⟶ N) (ψ : M' ⟶ N') :
    pointNumber (φ ⊗ₘ ψ) = pointNumber φ + pointNumber ψ := by
  obtain ⟨W, rfl⟩ := DefectBordism.exists_toHom_eq φ
  obtain ⟨V, rfl⟩ := DefectBordism.exists_toHom_eq ψ
  exact pointCount_tensor W V

theorem pointNumber_of_isIso (φ : M ⟶ N) [IsIso φ] : pointNumber φ = 0 := by
  have h := pointNumber_comp φ (inv φ)
  rw [IsIso.hom_inv_id, pointNumber_id] at h
  omega

end FurtherTheory
