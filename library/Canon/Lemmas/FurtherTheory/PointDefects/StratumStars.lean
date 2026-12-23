import Canon.Lemmas.DefectTQFT.Bord.RenamedCharts
import Canon.Lemmas.DefectTQFT.Bord.Suspension
import Canon.Lemmas.FurtherTheory.PointDefects.FineSubdivision
import Canon.Lemmas.FurtherTheory.PointDefects.StratumBalls
import Canon.Lemmas.FurtherTheory.PointDefects.SubdividedStars

/-!
# Stars of points of strata

In a fine subdivision of a bordism the simplices around a point of a stratum form a ball around
that point.  So a bordism is filled with the ball around a point of each of its strata.

* `FurtherTheory.closedStar K p`: the star of the vertex `p`.
* `FurtherTheory.exists_isStratumBall_closedStar`: it is a ball and can be cut out.
* `FurtherTheory.exists_eq_fill_of_isStratumBall`: the bordism is filled with the ball.
-/

open Finset CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.RTDefect FurtherTheory.PointDefects
open DefectTQFT.DefectBordism (IsInsertion)

noncomputable section

universe u

namespace FurtherTheory

section Complex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The end cones of a reversed complex are reversed. -/
theorem endCone_reverse (M : StratifiedComplex L (c + 1)) (v : ℕ) (κ : ℤˣ) :
    M.reverse.endCone v κ = (M.endCone v κ).reverse := by
  refine ext_of_isTop (fun _ => rfl) fun s hs => ?_
  rw [orient_reverse (P := M.endCone v κ) hs]
  obtain ⟨x, hx, hc⟩ := hs
  have hx' : (if s = ∅ ∨ v ∈ (s.erase 0).image (· - 1) then none
    else M.label (insert v ((s.erase 0).image (· - 1)))) = some x := hx
  have htop : M.IsTop (insert v ((s.erase 0).image (· - 1))) := by
    split_ifs at hx' with h
    refine ⟨x, hx', ?_⟩
    have h' := M.card_le hx'
    have hinj : Set.InjOn (fun w => w - 1) (s.erase 0 : Set ℕ) := fun a ha b hb hab => by
      have ha0 := (mem_erase.1 (mem_coe.1 ha)).1
      have hb0 := (mem_erase.1 (mem_coe.1 hb)).1
      have hab' : a - 1 = b - 1 := hab
      omega
    rw [card_insert_of_notMem fun hv => h (.inr hv), card_image_of_injOn hinj] at h' ⊢
    have := pred_card_le_card_erase (a := 0) (s := s)
    omega
  simp only [endCone, topOrient]
  rw [if_pos ⟨x, hx, hc⟩, if_pos ⟨x, hx, hc⟩, orient_reverse htop]
  simp

/-- The closed star of a vertex. -/
def closedStar (K : StratifiedComplex L c) (p : ℕ) : StratifiedComplex L c :=
  K.restrict (fun s => insert p s ∈ K.faces) fun _ t _ h hts _ =>
    K.isSome_of_subset h (insert_subset_insert p hts) (insert_nonempty p t)

variable {K : StratifiedComplex L c} {p : ℕ}

theorem mem_faces_closedStar {s : Finset ℕ} :
    s ∈ (closedStar K p).faces ↔ s ∈ K.faces ∧ insert p s ∈ K.faces :=
  mem_faces_restrict

/-- The link of a vertex is that in its star. -/
theorem link_closedStar : (closedStar K p).link p = K.link p := by
  refine (eq_of_sub ((sub_restrict _ _ _).link _) fun s hs => ?_).symm
  obtain ⟨h, hne, hins⟩ := mem_faces_link.1 hs
  exact mem_faces_link.2 ⟨h, hne, mem_faces_closedStar.2 ⟨hins, by rwa [insert_idem]⟩⟩

/-- The star of a vertex is a cone if every simplex with the vertex lies in the stratum of its
face opposite to the vertex. -/
theorem isConeAt_closedStar (hp : {p} ∈ K.faces)
    (h : ∀ s ∈ K.faces, p ∈ s → s ≠ {p} → K.label (s.erase p) = K.label s) :
    IsConeAt (closedStar K p) p where
  apex := mem_faces_closedStar.2 ⟨hp, by simpa using hp⟩
  insert_mem s hs := by
    have hs' := (mem_faces_closedStar.1 hs).2
    exact mem_faces_closedStar.2 ⟨hs', by rwa [insert_idem]⟩
  label_insert s hs hne := by
    obtain ⟨hsK, hs'⟩ := mem_faces_closedStar.1 hs
    have hsub : Sub (closedStar K p) K := sub_restrict _ _ _
    rw [← hsub.label_eq s hs, ← hsub.label_eq _ (mem_faces_closedStar.2 ⟨hs', by
      rwa [insert_idem]⟩)]
    by_cases hps : p ∈ s
    · rw [insert_eq_of_mem hps]
    · rw [← h _ hs' (mem_insert_self p s) fun h' => hps ?_, erase_insert hps]
      obtain ⟨v, hv⟩ := nonempty_of_mem_faces hsK
      exact mem_singleton.1 (h' ▸ mem_insert_of_mem hv) ▸ hv

end Complex

variable {n : ℕ} {E : DefectTQFT.DefectData.{u} (n + 1)} {M N S : DefectObj E}

/-- **The star of a point of a stratum is a ball**, and it can be cut out: this holds if every
simplex with the point lies in the stratum of its face opposite to the point and the star is away
from the ends. -/
theorem exists_isStratumBall_closedStar (P : DefectBordism M N) {p : ℕ} {x : Σ i, E.Label i}
    (hp : P.complex.label {p} = some x)
    (hcone : ∀ s ∈ P.complex.faces, p ∈ s → s ≠ {p} →
      P.complex.label (s.erase p) = P.complex.label s)
    (hi : Disjoint (closedStar P.complex p).vertices (P.inMap '' M.complex.vertices))
    (ho : Disjoint (closedStar P.complex p).vertices (P.outMap '' N.complex.vertices)) :
    ∃ (L : DefectObj E) (T : DefectBordism (DefectObj.empty E) L) (R : _),
      IsStratumBall T x ∧ IsInsertion P T id R := by
  have hpK : {p} ∈ P.complex.faces := mem_faces.2 (by rw [hp]; rfl)
  have hT := isConeAt_closedStar hpK hcone
  have hsub : Sub (closedStar P.complex p) P.complex := sub_restrict _ _ _
  have hmod : IsModelledAt E.adjacency P.complex p :=
    P.isModelled p hpK (Set.disjoint_left.1 hi hT.apex) (Set.disjoint_left.1 ho hT.apex)
  let L : DefectObj E := ⟨(P.complex.link p).reverse,
    fun v hv => (isModelledAt_link hmod hv).reverse Nat.one_pos⟩
  have hL : ∀ s, s ∈ L.complex.faces ↔ s ∈ (closedStar P.complex p).faces ∧ p ∉ s := fun s => by
    rw [← hT.mem_faces_link, link_closedStar]
    rfl
  have h0 : ∀ s, s ∉ (DefectObj.empty E).complex.faces := fun s => Bool.false_ne_true
  let T : DefectBordism (DefectObj.empty E) L :=
    { complex := closedStar P.complex p
      inMap := id
      outMap := id
      injOn_in := Set.injOn_id _
      injOn_out := Set.injOn_id _
      label_in := fun s hs => absurd hs (h0 s)
      label_out := fun s hs => by
        obtain ⟨hs', hps⟩ := (hL s).1 hs
        rw [image_id, ← hT.label_link hs' hps, link_closedStar]
        rfl
      disjoint_ends := Set.disjoint_left.2 fun v ⟨u, hu, _⟩ => absurd hu (h0 _)
      isModelled := fun v hv _ hv' => by
        obtain rfl : v = p := by_contra fun hvp =>
          hv' ⟨v, (hL _).2 ⟨hv, fun h => hvp (mem_singleton.1 h).symm⟩, rfl⟩
        exact hmod.of_equivalent (hsub.label_eq _ hv).symm
          (fun h => (hsub.orient_eq _ ((hsub.isTop_iff hv).1 h)).symm)
          (by rw [link_closedStar]; exact ⟨Iso.refl _⟩)
      cone_in := fun v hv => absurd hv (h0 _)
      cone_out := fun v hv => by
        have hv' : v ∈ ((closedStar P.complex p).link p).vertices := by rwa [link_closedStar]
        have h := equivalentRel_link_of_isConeAt hT hv'
        rw [link_closedStar, endCone_neg_one, ← endCone_reverse] at h
        exact h }
  have hLid : ∀ v, v ∈ id '' L.complex.vertices ↔ v ∈ (closedStar P.complex p).vertices ∧ p ≠ v :=
    fun v => by
      rw [Set.image_id]
      exact (hL {v}).trans (and_congr_right fun _ => not_congr mem_singleton)
  refine ⟨L, T, P.complex.avoid p, ⟨p, fun h => ((hLid p).1 h).2 rfl, hT,
    (hsub.label_eq _ hT.apex).symm.trans hp,
    fun s hs hps => ⟨s, (hL s).2 ⟨hs, hps⟩, image_id⟩⟩, ?_⟩
  have hR : Sub (P.complex.avoid p) P.complex := sub_restrict _ _ _
  exact {
    outMap_eq := fun _ _ => rfl
    injOn := Set.injOn_id _
    complex_eq := by
      rw [map_id]
      refine eq_union_of_subs hR hsub fun s hs => ?_
      by_cases hps : p ∈ s
      · exact .inr (mem_faces_closedStar.2 ⟨hs, by rwa [insert_eq_of_mem hps]⟩)
      · exact .inl (mem_faces_restrict.2 ⟨hs, hps⟩)
    meet := by
      rw [map_id]
      exact .of_subs hR hsub fun s hs hs' =>
        ⟨s, (hL s).2 ⟨hs', (mem_faces_restrict.1 hs).2⟩, image_id, Set.injOn_id _⟩
    image_mem := fun t ht => by
      rw [image_id]
      exact mem_faces_restrict.2 ⟨hsub.mem_faces ((hL t).1 ht).1, ((hL t).1 ht).2⟩
    disjoint_in := by rwa [Set.image_id]
    disjoint_out := by rwa [Set.image_id] }

/-- **Balls at points of strata**: a bordism with a point of a stratum of positive dimension away
from its ends is filled with the ball around such a point. -/
theorem exists_eq_fill_of_isStratumBall (P : DefectBordism M N) {v : ℕ} {x : Σ i, E.Label i}
    (hx : 1 ≤ (x.1 : ℕ)) (hv : P.complex.label {v} = some x)
    (hi : v ∉ P.inMap '' M.complex.vertices) (ho : v ∉ P.outMap '' N.complex.vertices)
    {B : DefectBordism (DefectObj.empty E) S} (hB : IsStratumBall B x) :
    ∃ V : M ⊗ S ⟶ N, P.toHom = fill B.toHom V := by
  obtain ⟨A, C, g, -, hC, -, hg, -⟩ := exists_fine_subdivision (Iso.refl P.complex)
  obtain ⟨M', N', P', a, b, hP⟩ := exists_isSubdivision P hC
  have hvP : v ∈ P.complex.vertices := mem_faces.2 (by rw [hv]; rfl)
  obtain ⟨p, hp, hpv⟩ := hC.exists_eq_single hvP
  obtain rfl := hP.complex_eq
  have hpx : P'.complex.label {p} = some x := by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hp
    have him : imageSimplex P.complex g {p} = {v} := by
      ext w
      rw [imageSimplex, singleton_biUnion, hpv, mem_support, mem_singleton]
      refine ⟨fun h => by_contra fun hw => h.2 (Pi.single_eq_of_ne hw 1), ?_⟩
      rintro rfl
      exact ⟨mem_vertexFinset.2 hvP, by simp⟩
    rw [hy, ← hC.label_imageSimplex hy, him, hv]
  have hpos : ∀ w ∈ (closedStar P'.complex p).vertices, 0 < g w v := fun w hw =>
    hg _ (mem_faces_closedStar.1 hw).2 p (mem_insert_self _ _) v hpv w
      (mem_insert_of_mem (mem_singleton_self w))
  obtain ⟨L, T, R, hT, hR⟩ := exists_isStratumBall_closedStar P' hpx
    (fun s hs hps hne => label_erase hC hpv hs (hg s hs p hps v hpv) hps hne)
    (Set.disjoint_left.2 fun w hw ⟨u, hu, huw⟩ => (hpos w hw).ne' (huw ▸
      apply_eq_zero_of_isAlong hC (marks_in P'.hasEnds) hP.isAlong_in hi hu))
    (Set.disjoint_left.2 fun w hw ⟨u, hu, huw⟩ => (hpos w hw).ne' (huw ▸
      apply_eq_zero_of_isAlong hC (marks_out P'.hasEnds) hP.isAlong_out ho hu))
  obtain ⟨e⟩ := equivalent_of_isStratumBall hx hB hT
  refine ⟨(isoOfIso a).inv ▷ S ≫ (M' ◁ isoHom e ≫ (rest hR).toHom) ≫ isoHom b, ?_⟩
  rw [← comp_fill_comp, ← fill_comp, toHom_comp_isoHom_of_isStratumBall hx hB hT,
    ← toHom_eq_fill_rest, ← hP.isoHom_comp_toHom]
  exact ((isoOfIso a).inv_hom_id_assoc _).symm

end FurtherTheory

end
