import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets
import Canon.Lemmas.DefectTQFT.Bord.TensorLaws
import Canon.Lemmas.DefectTQFT.TrivialRT.Decorate.Models

/-!
# Orientations at the outgoing end

At the outgoing end of a decorated bordism the strata continue those of the end outwards: a simplex
next to a top simplex of the end lies on the inner side of it.

## Main results

* `FurtherTheory.cofaceSign_outMap`.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- The staircase over a simplex of an end that leaves the lower level at its last vertex. -/
theorem label_prism_last {K : StratifiedComplex D.Label 1} {s : Finset ℕ} {w : ℕ} (hw : w ∈ s)
    (hmax : ∀ v ∈ s, v ≤ w) :
    (prism K).label (insert (3 * w + 1) (s.image (3 * ·))) = K.label s := by
  have himg : (insert (3 * w + 1) (s.image (3 * ·))).image (· / 3) = s := by
    rw [image_insert, image_image, show (3 * w + 1) / 3 = w by omega,
      show ((· / 3) ∘ (3 * ·) : ℕ → ℕ) = id from funext fun v => by simp, image_id,
      insert_eq_self.2 hw]
  rw [label_prism_def, prismLabel, if_pos, himg]
  refine ⟨fun p hp q hq => ?_, fun p hp q hq hpq => ?_⟩
  · have : p % 3 ≤ 1 := by
      rcases mem_insert.1 hp with rfl | hp
      · omega
      · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
        simp
    omega
  · rcases mem_insert.1 hq with rfl | hq
    · rcases mem_insert.1 hp with rfl | hp
      · omega
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
        have := hmax v hv
        show 3 * v / 3 ≤ _
        omega
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hq
      simp at hpq

/-- At the outgoing end of a bordism a stratum is oriented by the stratum of the end followed by the
direction outwards. -/
theorem cofaceSign_outMap (B : DefectBordism M N) {s : Finset ℕ} (hs : N.complex.IsTop s) {a : ℕ}
    (ha : B.complex.IsCoface (s.image B.outMap) a) :
    B.complex.cofaceSign (s.image B.outMap) a =
      -(N.complex.orient s * relabelSign B.outMap s) := by
  have hB := isDecorated_toPrebordism B
  have hC := isDecorated_cylinder N
  have hfac := (hB.comp hC).hasFacets
  obtain ⟨sA, sC, -⟩ := subs_comp hB.toHasEnds hC.toHasEnds
  obtain ⟨x, hx, hxc⟩ := id hs
  have hsf := hs.mem_faces
  have hinj : Set.InjOn B.outMap s := B.injOn_out.mono fun _ hv => mem_vertices_of_mem hsf hv
  have hlab := B.label_out s hsf
  have h3 : StrictMono (3 * · : ℕ → ℕ) := fun a b h => by simp only; omega
  have h3' : Set.InjOn (3 * · : ℕ → ℕ) B.complex.vertices := h3.injective.injOn
  -- the simplex of the end in the composite
  set f := s.image B.outMap with hf
  have hfc : f.card = x.1 := by rw [hf, card_image_of_injOn hinj]; omega
  have hff : f ∈ B.complex.faces := by rw [mem_faces, hlab]; exact hsf
  have hF : ((B.toPrebordism.comp (cylinder N)).complex).label (f.image (3 * ·)) = some x := by
    have h := sA.label_eq (f.image (3 * ·)) ((mem_faces_map h3').2 ⟨f, hff, rfl⟩)
    rw [h, show B.toPrebordism.complex = B.complex from rfl,
      label_map_image h3' (subset_vertexFinset hff), hlab, hx]
  have hends : f.image (3 * ·) ∉
      (·.image (B.toPrebordism.comp (cylinder N)).inMap) '' M.complex.faces ∪
        (·.image (B.toPrebordism.comp (cylinder N)).outMap) '' N.complex.faces := by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hsf
    have hvF : 3 * B.outMap v ∈ f.image (3 * ·) := mem_image_of_mem _ (mem_image_of_mem _ hv)
    rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
    · obtain ⟨w, hw, hwv⟩ := mem_image.1 (he.symm ▸ hvF)
      replace hwv : 3 * B.inMap w = 3 * B.outMap v := hwv
      exact Set.disjoint_left.1 B.disjoint_ends ⟨w, mem_vertices_of_mem ht hw, rfl⟩
        ⟨v, mem_vertices_of_mem hsf hv, by omega⟩
    · obtain ⟨w, hw, hwv⟩ := mem_image.1 (he.symm ▸ hvF)
      replace hwv : 3 * (3 * w + 2) + 2 = 3 * B.outMap v := hwv
      omega
  obtain ⟨p, q, hpq, hall, hsign⟩ := hfac.exists_two _ hends x hF
    (by rw [card_image_of_injective _ h3.injective, hfc])
  -- the coface in the bordism
  have hins : (insert a f).image (3 * ·) = insert (3 * a) (f.image (3 * ·)) := image_insert _ _ _
  have haf : insert a f ∈ B.complex.faces := by rw [mem_faces, ha.2, hlab]; exact hsf
  have haT : B.complex.IsTop (insert a f) :=
    ⟨x, ha.2.trans (hlab.trans hx), by rw [card_insert_of_notMem ha.1, hfc]⟩
  have haF : 3 * a ∉ f.image (3 * ·) := fun h => by
    obtain ⟨b, hb, hba⟩ := mem_image.1 h
    exact ha.1 (h3.injective hba ▸ hb)
  have hA := orient_map_image h3' haT
  have hcA : (B.toPrebordism.comp (cylinder N)).complex.IsCoface (f.image (3 * ·)) (3 * a) := by
    refine ⟨haF, ?_⟩
    rw [hF, ← hins]
    refine (sA.label_eq _ hA.1.mem_faces).trans ?_
    exact (label_map_image h3' (subset_vertexFinset haf)).trans (ha.2.trans (hlab.trans hx))
  have hsA : (B.toPrebordism.comp (cylinder N)).complex.cofaceSign (f.image (3 * ·)) (3 * a) =
      B.complex.cofaceSign f a := by
    have h1 : (B.toPrebordism.comp (cylinder N)).complex.orient (insert (3 * a) (f.image (3 * ·))) =
        B.complex.orient (insert a f) := by
      rw [← hins, sA.orient_eq _ hA.1]
      exact hA.2.trans (by rw [relabelSign_of_strictMono h3, mul_one])
    rw [cofaceSign_eq, cofaceSign_eq, h1,
      show ({3 * a} : Finset ℕ) = ({a} : Finset ℕ).image (3 * ·) from (image_singleton _ _).symm,
      shuffleSign_image_of_strictMono h3]
  -- the coface in the collar
  obtain ⟨w, hw, hmax⟩ := s.exists_max_image id (nonempty_of_mem_faces hsf)
  set g := collarMap B.toPrebordism (cylinder N) with hg
  have hgi : Set.InjOn g (prism N.complex).vertices := injOn_collarMap hB.toHasEnds hC.toHasEnds
  set r := insert (3 * w + 1) (s.image (3 * ·)) with hr
  have hwr : 3 * w + 1 ∉ s.image (3 * ·) := fun h => by
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    omega
  have hrl : (prism N.complex).label r = some x := (label_prism_last hw hmax).trans hx
  have hrT : (prism N.complex).IsTop r :=
    ⟨x, hrl, by rw [hr, card_insert_of_notMem hwr, card_image_of_injective _ h3.injective]; omega⟩
  have hgl : (s.image (3 * ·)).image g = f.image (3 * ·) := by
    rw [image_image, hf, image_image]
    refine image_congr fun v _ => ?_
    show g (3 * v) = 3 * B.outMap v
    rw [hg, collarMap_low _ _ (by omega), show 3 * v / 3 = v by omega]
    rfl
  have hgw : g (3 * w + 1) = 3 * w + 1 := collarMap_mid _ _ (by omega)
  have hgr : r.image g = insert (3 * w + 1) (f.image (3 * ·)) := by
    rw [hr, image_insert, hgl, hgw]
  have hC' := orient_map_image hgi hrT
  have hwF : 3 * w + 1 ∉ f.image (3 * ·) := fun h => by
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    omega
  have hcC : (B.toPrebordism.comp (cylinder N)).complex.IsCoface (f.image (3 * ·)) (3 * w + 1) := by
    refine ⟨hwF, ?_⟩
    rw [hF, ← hgr]
    refine (sC.label_eq _ hC'.1.mem_faces).trans ?_
    exact (label_map_image hgi (subset_vertexFinset hrT.mem_faces)).trans hrl
  have hsC : (B.toPrebordism.comp (cylinder N)).complex.cofaceSign (f.image (3 * ·)) (3 * w + 1) =
      N.complex.orient s * relabelSign B.outMap s := by
    have h1 : r.image (· / 3) = s := by
      rw [hr, image_insert, image_image, show (3 * w + 1) / 3 = w by omega,
        show ((· / 3) ∘ (3 * ·) : ℕ → ℕ) = id from funext fun v => by simp, image_id,
        insert_eq_self.2 hw]
    have h2 : (r.filter fun p => ∃ q ∈ r, q % 3 < p % 3) = {3 * w + 1} := by
      ext p
      rw [mem_filter, mem_singleton]
      refine ⟨fun ⟨hp, q, _, hqp⟩ => (mem_insert.1 hp).resolve_right fun h => ?_, ?_⟩
      · obtain ⟨v, -, rfl⟩ := mem_image.1 h
        simp at hqp
      · rintro rfl
        exact ⟨mem_insert_self _ _, 3 * w, mem_insert_of_mem (mem_image_of_mem _ hw), by omega⟩
    have h4 : shuffleSign (s.image (3 * ·)) {3 * w + 1} = 1 := by
      rw [shuffleSign_singleton_right, filter_eq_empty_iff.2, card_empty, pow_zero]
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      have : v ≤ w := hmax v hv
      show ¬ 3 * w + 1 < 3 * v
      omega
    have h5 : relabelSign g (s.image (3 * ·)) = relabelSign B.outMap s := by
      have h6 : g ∘ (3 * ·) = (3 * ·) ∘ B.outMap := funext fun v => by
        show g (3 * v) = 3 * B.outMap v
        rw [hg, collarMap_low _ _ (by omega), show 3 * v / 3 = v by omega]
        rfl
      have h7 := relabelSign_comp (s := s) (f := (3 * ·)) (g := g) h3.injective.injOn
        (hgi.mono fun p hp => mem_vertices_of_mem hrT.mem_faces (mem_insert_of_mem hp))
      rw [h6, relabelSign_comp hinj h3.injective.injOn, relabelSign_of_strictMono h3,
        relabelSign_of_strictMono h3, mul_one, one_mul] at h7
      exact h7.symm
    have h8 := relabelSign_insert hwr
      (hgi.mono fun p hp => mem_vertices_of_mem hrT.mem_faces hp : Set.InjOn g (r : Set ℕ))
    rw [hgl, hgw, h4, h5, one_mul] at h8
    rw [cofaceSign_eq, ← hgr, sC.orient_eq _ hC'.1, hC'.2, orient_prism hrT, h1, h2, card_singleton,
      mul_assoc]
    rw [show (-1 : ℤˣ) ^ (1 + 1) = 1 from rfl, mul_one]
    exact congrArg _ h8
  have hne : 3 * a ≠ 3 * w + 1 := by omega
  rw [← hsA, ← hsC]
  rcases (hall _).1 hcA with h | h <;> rcases (hall _).1 hcC with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · rw [h, h', hsign, neg_neg]
  · rw [h, h', hsign]
  · exact absurd (h.trans h'.symm) hne

end FurtherTheory
