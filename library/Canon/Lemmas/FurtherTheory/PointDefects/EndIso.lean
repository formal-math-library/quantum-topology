import Canon.Lemmas.FurtherTheory.PointDefects.EndSign
import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder

/-!
# Isomorphisms of bordisms on their outgoing ends

An isomorphism of the complexes of two decorated bordisms that carries the outgoing end of the one
to that of the other is an isomorphism of these ends.  It keeps the orientations of the strata of
the end because these, followed by the direction outwards, are those of the strata of the bordism.

## Main definitions and results

* `FurtherTheory.IsOutEnd K P`: the simplices of `K` form an outgoing end of `P`.
* `FurtherTheory.IsOutEnd.exists_iso`: a map linear on simplices is an isomorphism of such ends.
* `FurtherTheory.exists_iso_of_isAlong_out`: so is an isomorphism of bordisms.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism FurtherTheory.RTDefect

noncomputable section

universe u

namespace FurtherTheory

section Ends

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u}

/-- A common point of two complexes lies over a common simplex. -/
theorem support_eq_of_val_eq {P : StratifiedComplex L c} {Q : StratifiedComplex L c'} {x : P.Space}
    {y : Q.Space} (h : x.1 = y.1) : P.support x.1 = Q.support y.1 := by
  ext v
  rw [← ne_zero_iff_mem_support, ← ne_zero_iff_mem_support, h]

/-- The points of a complex that are points of another one. -/
theorem exists_common_point_iff {P : StratifiedComplex L c} {Q : StratifiedComplex L c'}
    (x : P.Space) : (∃ y : Q.Space, y.1 = x.1) ↔ P.support x.1 ∈ Q.faces :=
  ⟨fun ⟨y, hy⟩ => support_eq_of_val_eq hy ▸ y.2.2.2.1, fun h => ⟨⟨x.1,
    mem_points_of_mem_faces h x.2.1 (fun _ => eq_zero_of_support_subset x subset_rfl)
      (sum_eq_one P x (filter_subset _ _) subset_rfl)⟩, rfl⟩⟩

/-- The simplices of `K` are some of `P`, and beside those top in their strata the strata of `P`
are oriented by the strata of `K` followed by the direction outwards. -/
structure IsOutEnd (K : StratifiedComplex L 1) (P : StratifiedComplex L 0) : Prop where
  label_eq : ∀ s ∈ K.faces, P.label s = K.label s
  exists_coface : ∀ s, K.IsTop s → ∃ a, P.IsCoface s a
  cofaceSign_eq : ∀ s a, K.IsTop s → P.IsCoface s a → P.cofaceSign s a = -K.orient s

namespace IsOutEnd

variable {R P : StratifiedComplex L 0} {S K : StratifiedComplex L 1} {g : ℕ → ℕ → ℝ}
  {h : R.Space ≃ₜ P.Space}

/-- The points of an end are points. -/
theorem exists_point (hK : IsOutEnd K P) (z : K.Space) : ∃ p : P.Space, p.1 = z.1 :=
  (exists_common_point_iff z).2 (by rw [mem_faces, hK.label_eq _ z.2.2.2.1]; exact z.2.2.2.1)

/-- The simplices over an end form an end. -/
theorem exists_comap (hK : IsOutEnd K P) (H : IsLinearChart R P g h) :
    ∃ S : StratifiedComplex L 1, IsOutEnd S R ∧
      ∀ x : R.Space, (∃ y : S.Space, y.1 = x.1) ↔ ∃ z : K.Space, z.1 = (h x).1 := by
  classical
  let lab : Finset ℕ → Option (Σ i, L i) := fun r =>
    if imageSimplex P g r ∈ K.faces then R.label r else none
  have hlab : ∀ {r x}, lab r = some x → R.label r = some x ∧
      K.label (imageSimplex P g r) = some x ∧ r.card ≤ (imageSimplex P g r).card := by
    intro r x hr
    simp only [lab] at hr
    split_ifs at hr with hrK
    exact ⟨hr, (hK.label_eq _ hrK).symm.trans (H.label_imageSimplex hr),
      H.card_le_imageSimplex (mem_faces.2 (by rw [hr]; rfl))⟩
  have hle : ∀ {r x}, lab r = some x → r.card + 1 ≤ x.1 + 1 := fun hr =>
    (Nat.add_le_add_right (hlab hr).2.2 1).trans (K.card_le (hlab hr).2.1)
  have htop : ∀ r, ∃ o : ℤˣ, (∃ x, lab r = some x ∧ r.card + 1 = x.1 + 1) →
      (∃ a, R.IsCoface r a) ∧ ∀ a, R.IsCoface r a → R.cofaceSign r a = -o := by
    intro r
    by_cases hr : ∃ x, lab r = some x ∧ r.card + 1 = x.1 + 1
    swap
    · exact ⟨1, fun h' => absurd h' hr⟩
    obtain ⟨x, hx, hc⟩ := hr
    obtain ⟨hRx, hKx, hcard⟩ := hlab hx
    have hKc := K.card_le hKx
    have hT : K.IsTop (imageSimplex P g r) := ⟨x, hKx, by omega⟩
    obtain ⟨φ, κ, hto, -, hsurj, hsign⟩ := H.sameCofaces hRx (by omega) (by omega)
    obtain ⟨b, hb⟩ := hK.exists_coface _ hT
    obtain ⟨a, ha, -⟩ := hsurj b hb
    refine ⟨κ * K.orient (imageSimplex P g r), fun _ => ⟨⟨a, ha⟩, fun a ha => ?_⟩⟩
    rw [← mul_neg, ← hK.cofaceSign_eq _ _ hT (hto a ha), hsign a ha, ← mul_assoc,
      Int.units_mul_self, one_mul]
  choose o ho using htop
  let S : StratifiedComplex L 1 :=
    { label := lab
      label_empty := by simp [lab, R.label_empty]
      finite_faces := R.finite_faces.subset fun r hr => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hr
        exact Option.isSome_iff_exists.2 ⟨x, (hlab hx).1⟩
      isSome_of_subset := fun s t hs hts ht => by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
        have htR : t ∈ R.faces :=
          R.isSome_of_subset (Option.isSome_iff_exists.2 ⟨x, (hlab hx).1⟩) hts ht
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 htR
        have htK : imageSimplex P g t ∈ K.faces :=
          K.isSome_of_subset (Option.isSome_iff_exists.2 ⟨x, (hlab hx).2.1⟩)
            (biUnion_subset_biUnion_of_subset_left _ hts)
            (nonempty_of_mem_faces (P := P) (mem_faces.2 (by rw [H.label_imageSimplex hy]; rfl)))
        simp only [lab, if_pos htK]
        exact htR
      card_le := fun s x hx => hle hx
      orient := topOrient lab 1 o
      orient_eq_one := topOrient_eq_one _ _ _ }
  refine ⟨S, ⟨fun s hs => ?_, fun s hs => (ho s hs).1, fun s a hs ha => ?_⟩, fun x => ?_⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    exact (hlab hx).1.trans hx.symm
  · rw [(ho s hs).2 a ha]
    exact congrArg _ (if_pos hs).symm
  · rw [exists_common_point_iff, exists_common_point_iff, H.support_apply]
    change (lab _).isSome ↔ _
    simp only [lab]
    split_ifs with hx
    · exact ⟨fun _ => hx, fun _ => x.2.2.2.1⟩
    · exact ⟨fun h' => by simp at h', fun h' => absurd h' hx⟩

/-- A map linear on simplices that carries one end into another keeps the orientations. -/
theorem orient_pos (hS : IsOutEnd S R) (hK : IsOutEnd K P) (H : IsLinearChart R P g h)
    {s t : Finset ℕ} (ht : t.card = s.card) (hsS : S.IsTop s) (htK : K.IsTop t)
    (hg : ∀ j, ∀ l ∉ t, g (s.orderEmbOfFin rfl j) l = 0) :
    0 < ((S.orient s : ℤ) : ℝ) * ((K.orient t : ℤ) : ℝ) *
      frameDet t ht fun j => g (s.orderEmbOfFin rfl j) := by
  obtain ⟨x, hx, hc⟩ := id hsS
  have hRx : R.label s = some x := (hS.label_eq s hsS.mem_faces).trans hx
  have hst : imageSimplex P g s = t := by
    refine eq_of_subset_of_card_le (biUnion_subset.2 fun i hi l hl => by_contra fun hlt => ?_)
      (ht.le.trans (H.card_le_imageSimplex (mem_faces.2 (by rw [hRx]; rfl))))
    obtain ⟨j, rfl⟩ : ∃ j, s.orderEmbOfFin rfl j = i :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hi)
    exact (mem_support.1 hl).2 (hg j l hlt)
  obtain ⟨a, ha⟩ := hS.exists_coface s hsS
  have hra : insert a s ∈ R.faces := mem_faces.2 (by rw [ha.2, hRx]; rfl)
  have hcard := H.card_imageSimplex_coface hRx (by omega) ha
  obtain ⟨b, hb, hbt⟩ : ∃ b ∉ t, imageSimplex P g (insert a s) = insert b t := by
    obtain ⟨b, hb, hbt⟩ := exists_mem_notMem_of_card_lt_card
      (show t.card < (imageSimplex P g (insert a s)).card by omega)
    refine ⟨b, hbt, (eq_of_subset_of_card_le (insert_subset hb (hst ▸
      biUnion_subset_biUnion_of_subset_left _ (subset_insert a s))) ?_).symm⟩
    rw [card_insert_of_notMem hbt]
    omega
  have key := H.cofaceSign_pos hRx (by omega) ha hcard
  have hT : (insert b t).card = s.card + 1 := by rw [card_insert_of_notMem hb, ht]
  simp only [hbt] at key
  rw [sideDet_eq_mul hb hT hg fun l hl => H.apply_eq_zero hra (mem_insert_self a s) (hbt ▸ hl),
    sideDet_single ht hb hT hg, hS.cofaceSign_eq s a hsS ha] at key
  have hsign := hK.cofaceSign_eq t b htK
    ⟨hb, by rw [← hbt, H.label_imageSimplex (ha.2.trans hRx), ← hst, H.label_imageSimplex hRx]⟩
  rw [StratifiedComplex.cofaceSign_eq, ← neg_eq_iff_eq_neg] at hsign
  rw [← hsign]
  refine pos_of_mul_pos_right (a := g a b) (lt_of_lt_of_eq key ?_)
    ((H.mem_points (mem_vertices_of_mem hra (mem_insert_self a s))).1 b)
  push_cast
  ring

/-- A map linear on simplices is an isomorphism of the ends that it carries to one another. -/
theorem exists_iso (hS : IsOutEnd S R) (hK : IsOutEnd K P) (H : IsLinearChart R P g h)
    (hSK : ∀ x : R.Space, (∃ y : S.Space, y.1 = x.1) ↔ ∃ z : K.Space, z.1 = (h x).1) :
    ∃ e : Iso S K, ∀ (y : S.Space) (x : R.Space), x.1 = y.1 → (e.toHomeomorph y).1 = (h x).1 := by
  let std : ℕ → ℕ → ℝ := fun k => Pi.single k 1
  have heval : ∀ (y : S.Space) (x : R.Space), x.1 = y.1 → evalAt S g y = (h x).1 := by
    intro y x hxy
    rw [H.eval, evalAt_eq_sum S g y (s := S.support y.1) (filter_subset _ _) subset_rfl,
      evalAt_eq_sum R g x (s := R.support x.1) (filter_subset _ _) subset_rfl,
      support_eq_of_val_eq hxy, hxy]
  have hstd : Function.Injective (evalAt K std) := fun x y hxy =>
    Subtype.ext ((evalAt_single x).symm.trans (hxy.trans (evalAt_single y)))
  have hinj : Function.Injective (evalAt S g) := fun y y' hyy => by
    obtain ⟨x, hx⟩ := hS.exists_point y
    obtain ⟨x', hx'⟩ := hS.exists_point y'
    rw [heval y x hx, heval y' x' hx'] at hyy
    exact Subtype.ext (by rw [← hx, ← hx', h.injective (Subtype.ext hyy)])
  refine ⟨isoOfEmbeddings S K g std hinj hstd (Set.Subset.antisymm
      (Set.range_subset_iff.2 fun y => ?_) (Set.range_subset_iff.2 fun z => ?_))
    (fun y z hyz => ?_) (fun s t k hs ht M hsS htK hM _ hMs => ?_), fun y x hxy => ?_⟩
  · obtain ⟨x, hx⟩ := hS.exists_point y
    obtain ⟨z, hz⟩ := (hSK x).1 ⟨y, hx.symm⟩
    exact ⟨z, by rw [evalAt_single, hz, heval y x hx]⟩
  · obtain ⟨p, hp⟩ := hK.exists_point z
    obtain ⟨y, hy⟩ := (hSK (h.symm p)).2 ⟨z, by rw [h.apply_symm_apply, hp]⟩
    exact ⟨y, by rw [evalAt_single, heval y _ hy.symm, h.apply_symm_apply, hp]⟩
  · obtain ⟨x, hx⟩ := hS.exists_point y
    rw [evalAt_single, heval y x hx] at hyz
    have e := H.labelAt_eq x
    rwa [labelAt, labelAt, support_eq_of_val_eq hx, support_eq_of_val_eq hyz,
      hK.label_eq _ z.2.2.2.1, hS.label_eq _ y.2.2.2.1] at e
  · subst hs
    obtain ⟨hsupp, hdet⟩ := of_single_eq_sum ht hM hMs
    calc (0 : ℝ) < _ := mul_pos (hS.orient_pos hK H ht hsS htK hsupp) (mul_self_pos.2 hM)
      _ = ((S.orient s : ℤ) : ℝ) * ((K.orient t : ℤ) : ℝ) * M.det *
          (M.det * frameDet t ht fun j => g (s.orderEmbOfFin rfl j)) := by ring
      _ = _ := by rw [hdet, mul_one]
  · rw [← heval y x hxy]
    exact (evalAt_single _).symm.trans (evalAt_isoOfEmbeddings S K g std hinj hstd _ _ _ y)

end IsOutEnd

end Ends

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {M N M' N' : DefectObj D}

/-- The outgoing end of a decorated bordism is one. -/
theorem isOutEnd_map_outMap (B : DefectBordism M N) :
    IsOutEnd (N.complex.map B.outMap) B.complex := by
  have hlab : ∀ s ∈ (N.complex.map B.outMap).faces,
      B.complex.label s = (N.complex.map B.outMap).label s := fun s hs => by
    obtain ⟨t, ht, rfl⟩ := exists_of_mem_faces_map hs
    rw [label_map_image B.injOn_out (subset_vertexFinset ht), B.label_out t ht]
  refine ⟨hlab, fun s hs => ?_, fun s a hs ha => ?_⟩ <;>
    obtain ⟨t, ht, -, rfl, -, ho⟩ := exists_of_isTop_map B.injOn_out hs
  · obtain ⟨x, hx, hxc⟩ := id hs
    obtain ⟨a, ha⟩ := (isDecorated_toPrebordism B).hasFacets.exists_one _
      (.inr ⟨t, ht.mem_faces, rfl⟩) x ((hlab _ hs.mem_faces).trans hx) (Nat.succ_injective hxc)
    exact ⟨a, (ha a).2 rfl⟩
  · rw [cofaceSign_outMap B ht ha, ho]

/-- **An isomorphism of bordisms along a map of the outgoing ends** is an isomorphism of these
ends. -/
theorem exists_iso_of_isAlong_out (B : DefectBordism M N) (B' : DefectBordism M' N')
    (E : Iso B.complex B'.complex) (f : N.complex.Space ≃ₜ N'.complex.Space)
    (h : IsAlong E B.outMap B'.outMap f) : ∃ e : Iso N.complex N'.complex, e.toHomeomorph = f := by
  obtain ⟨R, g, g', C, H, H'⟩ := E.exists_linearCharts
  obtain ⟨i, hi⟩ := exists_iso_map N.complex B.injOn_out
  obtain ⟨i', hi'⟩ := exists_iso_map N'.complex B'.injOn_out
  obtain ⟨S, hS, hSK⟩ := (isOutEnd_map_outMap B).exists_comap H
  -- the points of the two ends correspond
  have hend : ∀ p : B.complex.Space, (∃ z : (N.complex.map B.outMap).Space, z.1 = p.1) ↔
      ∃ z : (N'.complex.map B'.outMap).Space, z.1 = (E.toHomeomorph p).1 := fun p => by
    refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨w, rfl⟩ := i.toHomeomorph.surjective z
      exact ⟨i'.toHomeomorph (f w), by rw [hi', h w p (by rw [← hz, hi])]⟩
    · obtain ⟨w, rfl⟩ := (f.trans i'.toHomeomorph).surjective z
      obtain ⟨q, hq⟩ := (isOutEnd_map_outMap B).exists_point (i.toHomeomorph w)
      have e := h w q (by rw [hq, hi])
      rw [← hi', ← Homeomorph.trans_apply, hz] at e
      exact ⟨i.toHomeomorph w, by rw [← hq, E.toHomeomorph.injective (Subtype.ext e)]⟩
  obtain ⟨a, ha⟩ := hS.exists_iso (isOutEnd_map_outMap B) H hSK
  obtain ⟨a', ha'⟩ := hS.exists_iso (isOutEnd_map_outMap B') H' fun x => (hSK x).trans (hend (C x))
  refine ⟨i.trans (a.symm.trans (a'.trans i'.symm)), Homeomorph.ext fun z => ?_⟩
  set y := a.toHomeomorph.symm (i.toHomeomorph z) with hy
  obtain ⟨x, hx⟩ := hS.exists_point y
  have e := ha y x hx
  rw [hy, a.toHomeomorph.apply_symm_apply, hi] at e
  refine i'.toHomeomorph.symm_apply_eq.2 (Subtype.ext ?_)
  exact (ha' y x hx).trans ((h z (C x) e.symm).trans (hi' _).symm)

end FurtherTheory

end
