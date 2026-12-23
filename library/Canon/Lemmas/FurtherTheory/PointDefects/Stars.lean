import Canon.Lemmas.DefectTQFT.Bord.InteriorPiece
import Canon.Lemmas.DefectTQFT.Bord.Push
import Canon.Lemmas.FurtherTheory.PointDefects.Balls
import Canon.Lemmas.FurtherTheory.PointDefects.Invariance

/-!
# The star of a point

The simplices around a point of a decorated bordism form a ball around that point, provided that
every simplex containing the point lies in the stratum of its face opposite to the point.

## Main results

* `FurtherTheory.class_mk_reverse_link`: the link of a point is the sphere around it, reversed.
* `FurtherTheory.exists_star`: the star of a point is a ball, and it can be cut out.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.PointDefects
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {E : DefectData.{u} (n + 1)} {M N : DefectObj E}

/-- The link of a point, with its strata reversed, is the sphere around that point. -/
theorem class_mk_reverse_link {K : StratifiedComplex E.Label 0} {a : ℕ} {x : E.Label 0}
    (h : IsModelledAt E.adjacency K a) (ha : K.label {a} = some ⟨0, x⟩) :
    Class.mk (K.link a).reverse = E.adjacency 0 x (K.orient {a}) := by
  obtain ⟨y, o, hy, -, hmod⟩ := h
  obtain rfl := Option.some_inj.1 (ha.symm.trans hy)
  rcases hmod with ⟨h0, -, -⟩ | ⟨i, y, ε, S, hxy, hS, hε, -, ho, ⟨e⟩⟩
  · exact absurd (congrArg Fin.val h0) (by simp)
  obtain rfl : i = 0 := Fin.ext (congrArg (fun z => (z.1 : ℕ)) hxy).symm
  obtain rfl : x = y := eq_of_heq (Sigma.mk.inj hxy).2
  obtain rfl := ho rfl
  have hj : joinSphere 1 (⟨0, x⟩ : Σ i, E.Label i) 1 S = S.reverse.map (2 * · + 1) :=
    joinSphere_self (⟨0, x⟩ : Σ i, E.Label i) 1 S
  obtain ⟨e', -⟩ := exists_iso_map S.reverse (f := (2 * · + 1)) fun p _ q _ hpq => by
    simpa using hpq
  rw [← hε rfl, one_mul, ← hS]
  refine class_mk_eq_mk_iff.2 (equivalent_of_reverse ?_)
  rw [reverse_reverse_eq]
  exact ⟨(hj ▸ e).trans e'.symm⟩

/-- The bordism `T` is the star of the vertex `a` of the complex `K`. -/
structure IsStar {L : DefectObj E} (T : DefectBordism (DefectObj.empty E) L)
    (K : StratifiedComplex E.Label 0) (a : ℕ) : Prop where
  link_eq : T.complex.link a = L.complex.reverse
  notMem : a ∉ L.complex.vertices
  mem_faces_iff : ∀ s, s ∈ T.complex.faces ↔ s ∈ K.faces ∧ insert a s ∈ K.faces

/-- **The star of a point is a ball**: if every simplex that contains the point `a` lies in the
stratum of its face opposite to `a`, then the simplices around `a` form the ball around a point
with the label and the sign of `a`.  It can be cut out of every part of the bordism that contains
it away from the ends. -/
theorem exists_star (P : DefectBordism M N) {a : ℕ} {x : E.Label 0}
    (ha : P.complex.label {a} = some ⟨0, x⟩)
    (hcone : ∀ s ∈ P.complex.faces, a ∈ s → s ≠ {a} →
      P.complex.label (s.erase a) = P.complex.label s) :
    ∃ (L : DefectObj E) (T : DefectBordism (DefectObj.empty E) L),
      IsPointBall T x (P.complex.orient {a}) ∧ IsStar T P.complex a ∧
      ∀ {M₁ N₁ : DefectObj E} (Q : DefectBordism M₁ N₁), Sub Q.complex P.complex →
        T.complex.faces ⊆ Q.complex.faces →
        Disjoint T.complex.vertices (Q.inMap '' M₁.complex.vertices) →
        Disjoint T.complex.vertices (Q.outMap '' N₁.complex.vertices) →
        ∃ R, IsInsertion Q T id R := by
  have hav : {a} ∈ P.complex.faces := mem_faces.2 (by rw [ha]; rfl)
  have hend : ∀ (K : DefectObj E) (v : ℕ), K.complex.label {v} ≠ some ⟨0, x⟩ := fun K v h => by
    simpa using K.complex.card_le h
  have hmod : IsModelledAt E.adjacency P.complex a := P.isModelled a hav
    (fun ⟨v, hv, hva⟩ => hend M v (by rw [← P.label_in _ hv, image_singleton, hva, ha]))
    fun ⟨v, hv, hva⟩ => hend N v (by rw [← P.label_out _ hv, image_singleton, hva, ha])
  let L : DefectObj E := ⟨(P.complex.link a).reverse,
    fun v hv => (isModelledAt_link hmod hv).reverse Nat.one_pos⟩
  have hL : ∀ {s}, s ∈ L.complex.faces ↔ a ∉ s ∧ s.Nonempty ∧ insert a s ∈ P.complex.faces :=
    mem_faces_link
  have haL : a ∉ L.complex.vertices := fun h => (hL.1 h).1 (mem_singleton_self a)
  let T := pointBall L a haL x (P.complex.orient {a}) (class_mk_reverse_link hmod ha)
  have hT : ∀ {s}, s ∈ T.complex.faces → a ∉ s → s ∈ L.complex.faces := fun {s} hs has => by
    have h := (mem_faces_ballComplex.1 hs).resolve_left fun h => has (h ▸ mem_singleton_self a)
    rwa [erase_eq_of_notMem has] at h
  have hfaces : ∀ s, s ∈ T.complex.faces ↔
      s ∈ P.complex.faces ∧ insert a s ∈ P.complex.faces := fun s => by
    refine mem_faces_ballComplex.trans ⟨?_, fun ⟨hs, has⟩ => or_iff_not_imp_left.2 fun hne => ?_⟩
    · rintro (rfl | h)
      · simpa using hav
      · obtain ⟨-, hne, hs⟩ := hL.1 h
        rw [insert_erase_insert_eq] at hs
        exact ⟨P.complex.isSome_of_subset hs (subset_insert a s) (hne.mono (erase_subset a s)), hs⟩
    · refine hL.2 ⟨notMem_erase a s, ?_, by rwa [insert_erase_insert_eq]⟩
      rw [nonempty_iff_ne_empty, Ne, erase_eq_empty_iff, not_or]
      exact ⟨(nonempty_of_mem_faces hs).ne_empty, hne⟩
  have hlink : T.complex.link a = P.complex.link a :=
    (link_ballComplex haL).trans (reverse_reverse_eq _)
  have hsub : Sub T.complex P.complex := by
    refine ⟨fun s hs => ?_, fun s hs => ?_⟩
    · change _ = if s = {a} then some ⟨0, x⟩ else (P.complex.link a).label (s.erase a)
      split_ifs with h
      · rw [h, ha]
      rw [label_link_of_mem ((mem_faces_ballComplex.1 hs).resolve_left h), insert_erase_insert_eq]
      by_cases has : a ∈ s
      · rw [insert_eq_of_mem has]
      · have hne : insert a s ≠ {a} := fun h' => by
          obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
          exact has (mem_singleton.1 (h' ▸ mem_insert_of_mem hv) ▸ hv)
        simpa [has] using hcone _ ((hfaces s).1 hs).2 (mem_insert_self a s) hne
    · have has := isConeAt_ballComplex.mem_of_isTop hs
      by_cases h : s = {a}
      · rw [h]
        exact orient_ballComplex_apex.symm
      have hs' : s.erase a ∈ (T.complex.link a).faces :=
        hlink ▸ (mem_faces_ballComplex.1 hs.mem_faces).resolve_left h
      have ht : (T.complex.link a).IsTop (s.erase a) :=
        (isTop_link hs').2 (by rwa [insert_erase has])
      have h₁ := orient_link ht
      rw [hlink, orient_link (hlink ▸ ht), insert_erase has] at h₁
      exact mul_right_cancel h₁
  refine ⟨L, T, ⟨a, isConeAt_ballComplex, if_pos rfl, orient_ballComplex_apex,
    fun s hs has => ⟨s, hT hs has, image_id⟩⟩, ⟨link_ballComplex haL, haL, hfaces⟩,
    fun Q hQ hTQ hi ho => ?_⟩
  have hTQ' : Sub T.complex Q.complex :=
    ⟨fun s hs => (hQ.label_eq s (hTQ hs)).symm.trans (hsub.label_eq s hs),
      fun s hs => (hQ.orient_eq s ((hQ.isTop_iff (hTQ hs.mem_faces)).1 (hsub.isTop hs))).symm.trans
        (hsub.orient_eq s hs)⟩
  have hR : Sub (Q.complex.avoid a) Q.complex := sub_restrict _ _ _
  exact ⟨Q.complex.avoid a, {
    outMap_eq := fun _ _ => rfl
    injOn := Set.injOn_id _
    complex_eq := by
      rw [map_id]
      refine eq_union_of_subs hR hTQ' fun s hs => ?_
      by_cases has : a ∈ s
      · have hs' := hQ.mem_faces hs
        exact .inr ((hfaces s).2 ⟨hs', by rwa [insert_eq_of_mem has]⟩)
      · exact .inl (mem_faces_restrict.2 ⟨hs, has⟩)
    meet := by
      rw [map_id]
      exact .of_subs hR hTQ' fun s hs hs' =>
        ⟨s, hT hs' (mem_faces_restrict.1 hs).2, image_id, Set.injOn_id _⟩
    image_mem := fun t ht => by
      have hat := (hL.1 ht).1
      rw [image_id]
      refine mem_faces_restrict.2 ⟨hTQ (mem_faces_ballComplex.2 (.inr ?_)), hat⟩
      rwa [erase_eq_of_notMem hat]
    disjoint_in := by rwa [Set.image_id]
    disjoint_out := by rwa [Set.image_id] }⟩

end FurtherTheory

end
