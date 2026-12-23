/-
Orientations at the incoming end of a decorated bordism.
-/
import Canon.Lemmas.FurtherTheory.PointDefects.EndSign

/-!
# Orientations at the incoming end

At the incoming end of a decorated bordism the strata of the end continue inwards: a simplex next to
a top simplex of the end lies on the outer side of it.

## Main results

* `FurtherTheory.cofaceSign_inMap`.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

/-- The staircase over a simplex of an end that reaches the upper level after its first vertex. -/
theorem label_prism_first {K : StratifiedComplex D.Label 1} {s : Finset ℕ} {w : ℕ} (hw : w ∈ s)
    (hmin : ∀ v ∈ s, w ≤ v) :
    (prism K).label (insert (3 * w + 1) (s.image (3 * · + 2))) = K.label s := by
  have himg : (insert (3 * w + 1) (s.image (3 * · + 2))).image (· / 3) = s := by
    rw [image_insert, image_image, show (3 * w + 1) / 3 = w by omega,
      show ((· / 3) ∘ (3 * · + 2) : ℕ → ℕ) = id from funext fun v => by
        show (3 * v + 2) / 3 = v
        omega, image_id, insert_eq_self.2 hw]
  rw [label_prism_def, prismLabel, if_pos, himg]
  refine ⟨fun p hp q hq => ?_, fun p hp q hq hpq => ?_⟩
  · have h : ∀ p ∈ insert (3 * w + 1) (s.image (3 * · + 2)), 1 ≤ p % 3 ∧ p % 3 ≤ 2 := by
      intro p hp
      rcases mem_insert.1 hp with rfl | hp
      · omega
      · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
        show 1 ≤ (3 * v + 2) % 3 ∧ (3 * v + 2) % 3 ≤ 2
        omega
    have := h p hp
    have := h q hq
    omega
  · rcases mem_insert.1 hp with rfl | hp
    · rcases mem_insert.1 hq with rfl | hq
      · omega
      · obtain ⟨v, hv, rfl⟩ := mem_image.1 hq
        have := hmin v hv
        show _ ≤ (3 * v + 2) / 3
        omega
    · obtain ⟨v, -, rfl⟩ := mem_image.1 hp
      have : (3 * v + 2) % 3 < q % 3 := hpq
      omega

/-- At the incoming end of a bordism a stratum is oriented by the stratum of the end followed by the
direction inwards. -/
theorem cofaceSign_inMap (B : DefectBordism M N) {s : Finset ℕ} (hs : M.complex.IsTop s) {a : ℕ}
    (ha : B.complex.IsCoface (s.image B.inMap) a) :
    B.complex.cofaceSign (s.image B.inMap) a = M.complex.orient s * relabelSign B.inMap s := by
  have hB := isDecorated_toPrebordism B
  have hC := isDecorated_cylinder M
  obtain ⟨-, sC, sA⟩ := subs_comp hC.toHasEnds hB.toHasEnds
  obtain ⟨x, hx, hxc⟩ := id hs
  have hsf := hs.mem_faces
  have hinj : Set.InjOn B.inMap s := B.injOn_in.mono fun _ hv => mem_vertices_of_mem hsf hv
  have hlab := B.label_in s hsf
  have h3 : StrictMono (3 * · + 2 : ℕ → ℕ) := fun a b h => by simp only; omega
  have h3' : Set.InjOn (3 * · + 2 : ℕ → ℕ) B.complex.vertices := h3.injective.injOn
  -- the simplex of the end in the composite
  set f := s.image B.inMap with hf
  have hfc : f.card = x.1 := by rw [hf, card_image_of_injOn hinj]; omega
  have hff : f ∈ B.complex.faces := by rw [mem_faces, hlab]; exact hsf
  have hF : (((cylinder M).comp B.toPrebordism).complex).label (f.image (3 * · + 2)) = some x := by
    have h := sA.label_eq (f.image (3 * · + 2)) ((mem_faces_map h3').2 ⟨f, hff, rfl⟩)
    rw [h, show B.toPrebordism.complex = B.complex from rfl,
      label_map_image h3' (subset_vertexFinset hff), hlab, hx]
  have hends : f.image (3 * · + 2) ∉
      (·.image ((cylinder M).comp B.toPrebordism).inMap) '' M.complex.faces ∪
        (·.image ((cylinder M).comp B.toPrebordism).outMap) '' N.complex.faces := by
    obtain ⟨v, hv⟩ := nonempty_of_mem_faces hsf
    have hvF : 3 * B.inMap v + 2 ∈ f.image (3 * · + 2) :=
      mem_image_of_mem (3 * · + 2) (mem_image_of_mem _ hv)
    rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
    · obtain ⟨w, hw, hwv⟩ := mem_image.1 (he.symm ▸ hvF)
      replace hwv : 3 * (3 * w) = 3 * B.inMap v + 2 := hwv
      omega
    · obtain ⟨w, hw, hwv⟩ := mem_image.1 (he.symm ▸ hvF)
      replace hwv : 3 * B.outMap w + 2 = 3 * B.inMap v + 2 := hwv
      exact Set.disjoint_left.1 B.disjoint_ends ⟨v, mem_vertices_of_mem hsf hv, rfl⟩
        ⟨w, mem_vertices_of_mem ht hw, by omega⟩
  obtain ⟨p, q, hpq, hall, hsign⟩ := (hC.comp hB).hasFacets.exists_two _ hends x hF
    (by rw [card_image_of_injective _ h3.injective, hfc])
  -- the coface in the bordism
  have hins : (insert a f).image (3 * · + 2) = insert (3 * a + 2) (f.image (3 * · + 2)) :=
    image_insert _ _ _
  have haf : insert a f ∈ B.complex.faces := by rw [mem_faces, ha.2, hlab]; exact hsf
  have haT : B.complex.IsTop (insert a f) :=
    ⟨x, ha.2.trans (hlab.trans hx), by rw [card_insert_of_notMem ha.1, hfc]⟩
  have haF : 3 * a + 2 ∉ f.image (3 * · + 2) := fun h => by
    obtain ⟨b, hb, hba⟩ := mem_image.1 h
    exact ha.1 (h3.injective hba ▸ hb)
  have hA := orient_map_image h3' haT
  have hcA : ((cylinder M).comp B.toPrebordism).complex.IsCoface (f.image (3 * · + 2))
      (3 * a + 2) := by
    refine ⟨haF, ?_⟩
    rw [hF, ← hins]
    refine (sA.label_eq _ hA.1.mem_faces).trans ?_
    exact (label_map_image h3' (subset_vertexFinset haf)).trans (ha.2.trans (hlab.trans hx))
  have hsA : ((cylinder M).comp B.toPrebordism).complex.cofaceSign (f.image (3 * · + 2))
      (3 * a + 2) = B.complex.cofaceSign f a := by
    have h1 : ((cylinder M).comp B.toPrebordism).complex.orient
        (insert (3 * a + 2) (f.image (3 * · + 2))) = B.complex.orient (insert a f) := by
      rw [← hins, sA.orient_eq _ hA.1]
      exact hA.2.trans (by rw [relabelSign_of_strictMono h3, mul_one])
    rw [cofaceSign_eq, cofaceSign_eq, h1,
      show ({3 * a + 2} : Finset ℕ) = ({a} : Finset ℕ).image (3 * · + 2) from
        (image_singleton _ _).symm, shuffleSign_image_of_strictMono h3]
  -- the coface in the collar
  obtain ⟨w, hw, hmin⟩ := s.exists_min_image id (nonempty_of_mem_faces hsf)
  set g := collarMap (cylinder M) B.toPrebordism with hg
  have hgi : Set.InjOn g (prism M.complex).vertices := injOn_collarMap hC.toHasEnds hB.toHasEnds
  set r := insert (3 * w + 1) (s.image (3 * · + 2)) with hr
  have hwr : 3 * w + 1 ∉ s.image (3 * · + 2) := fun h => by
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    omega
  have hrl : (prism M.complex).label r = some x := (label_prism_first hw hmin).trans hx
  have hrT : (prism M.complex).IsTop r :=
    ⟨x, hrl, by rw [hr, card_insert_of_notMem hwr, card_image_of_injective _ h3.injective]; omega⟩
  have hgv : ∀ v, g (3 * v + 2) = 3 * B.inMap v + 2 := fun v => by
    rw [hg, collarMap_high _ _ (by omega), show (3 * v + 2) / 3 = v by omega]
    rfl
  have hgl : (s.image (3 * · + 2)).image g = f.image (3 * · + 2) := by
    rw [image_image, hf, image_image]
    exact image_congr fun v _ => hgv v
  have hgw : g (3 * w + 1) = 3 * w + 1 := collarMap_mid _ _ (by omega)
  have hgr : r.image g = insert (3 * w + 1) (f.image (3 * · + 2)) := by
    rw [hr, image_insert, hgl, hgw]
  have hC' := orient_map_image hgi hrT
  have hwF : 3 * w + 1 ∉ f.image (3 * · + 2) := fun h => by
    obtain ⟨v, -, hv⟩ := mem_image.1 h
    omega
  have hcC : ((cylinder M).comp B.toPrebordism).complex.IsCoface (f.image (3 * · + 2))
      (3 * w + 1) := by
    refine ⟨hwF, ?_⟩
    rw [hF, ← hgr]
    refine (sC.label_eq _ hC'.1.mem_faces).trans ?_
    exact (label_map_image hgi (subset_vertexFinset hrT.mem_faces)).trans hrl
  have hsC : ((cylinder M).comp B.toPrebordism).complex.cofaceSign (f.image (3 * · + 2))
      (3 * w + 1) = -(M.complex.orient s * relabelSign B.inMap s) := by
    have h1 : r.image (· / 3) = s := by
      rw [hr, image_insert, image_image, show (3 * w + 1) / 3 = w by omega,
        show ((· / 3) ∘ (3 * · + 2) : ℕ → ℕ) = id from funext fun v => by
          show (3 * v + 2) / 3 = v
          omega, image_id, insert_eq_self.2 hw]
    have h2 : (r.filter fun p => ∃ q ∈ r, q % 3 < p % 3) = s.image (3 * · + 2) := by
      ext p
      rw [mem_filter]
      refine ⟨fun ⟨hp, q, hq, hqp⟩ => (mem_insert.1 hp).resolve_left ?_, fun hp => ?_⟩
      · rintro rfl
        rcases mem_insert.1 hq with rfl | hq
        · omega
        · obtain ⟨v, -, rfl⟩ := mem_image.1 hq
          have : (3 * v + 2) % 3 < (3 * w + 1) % 3 := hqp
          omega
      · refine ⟨mem_insert_of_mem hp, 3 * w + 1, mem_insert_self _ _, ?_⟩
        obtain ⟨v, -, rfl⟩ := mem_image.1 hp
        show (3 * w + 1) % 3 < (3 * v + 2) % 3
        omega
    have h4 : shuffleSign (s.image (3 * · + 2)) {3 * w + 1} = (-1) ^ s.card := by
      rw [shuffleSign_singleton_right, filter_true_of_mem, card_image_of_injective _ h3.injective]
      intro p hp
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      have : w ≤ v := hmin v hv
      show 3 * w + 1 < 3 * v + 2
      omega
    have h5 : relabelSign g (s.image (3 * · + 2)) = relabelSign B.inMap s := by
      have h6 : g ∘ (3 * · + 2) = (3 * · + 2) ∘ B.inMap := funext hgv
      have h7 := relabelSign_comp (s := s) (f := (3 * · + 2)) (g := g) h3.injective.injOn
        (hgi.mono fun p hp => mem_vertices_of_mem hrT.mem_faces (mem_insert_of_mem hp))
      rw [h6, relabelSign_comp hinj h3.injective.injOn, relabelSign_of_strictMono h3,
        relabelSign_of_strictMono h3, mul_one, one_mul] at h7
      exact h7.symm
    have h8 := relabelSign_insert hwr
      (hgi.mono fun p hp => mem_vertices_of_mem hrT.mem_faces hp : Set.InjOn g (r : Set ℕ))
    rw [hgl, hgw, h4, h5] at h8
    rw [cofaceSign_eq, ← hgr, sC.orient_eq _ hC'.1, hC'.2, orient_prism hrT, h1, h2,
      card_image_of_injective _ h3.injective, mul_assoc, h8, pow_succ, mul_neg_one, mul_neg,
      neg_mul, mul_assoc, ← mul_assoc ((-1) ^ _), ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hne : 3 * a + 2 ≠ 3 * w + 1 := by omega
  rw [← hsA, ← neg_eq_iff_eq_neg.2 hsC]
  rcases (hall _).1 hcA with h | h <;> rcases (hall _).1 hcC with h' | h'
  · exact absurd (h.trans h'.symm) hne
  · rw [h, h', hsign, neg_neg]
  · rw [h, h', hsign]
  · exact absurd (h.trans h'.symm) hne

end FurtherTheory
