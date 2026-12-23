/-
Two plain discs next to a shaded disc have one further shaded disc in common.
-/
import Canon.Lemmas.Manifold3.ColourCover.Boundary
import Canon.Lemmas.Manifold3.ColourCover.LiftedQuad

/-!
# The disc opposite to a shaded disc

In a two-coloured pattern on the boundary of a three-manifold the plain discs are the vertices of a
triangulation, the shaded ones its triangles and the squares its edges.  Here it is shown that each
edge of a triangle belongs to a second triangle: between any two of the three plain arcs on the rim
of a shaded disc there is the side of a square.  Otherwise the squares at the rim would split into
those that touch the first arc and those that touch the second one, and the rim without the third
arc would not be connected.

## Main results

* `Canon.CirclePattern.isPreconnected_compl`: complements of connected sets of the circle.
* `Canon.CirclePattern.exists_square_between`: the square between two plain discs.
* `Canon.CirclePattern.existsUnique_opposite`: the opposite disc among the lifted discs.
-/

noncomputable section

open Set Topology TopManifold Manifold3 Manifold3.ColourPattern
open scoped unitInterval

namespace Canon.CirclePattern

/-- **The complement of a connected subset of the circle** is connected. -/
theorem isPreconnected_compl {A : Set Circle} (hA : IsPreconnected A) : IsPreconnected Aᶜ := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  have hlift : ∀ s (w : Circle), ∃ t ∈ Ico s (s + 2 * Real.pi), Circle.exp t = w := fun s w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨t', ht', he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos t s
    exact ⟨t', ht', he.symm⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  obtain ⟨t, ht, rfl⟩ := hlift s y
  have hopen : ∀ c d : ℝ, IsOpen (Circle.exp '' Ioo c d) := fun c d =>
    isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
  have hdisj : Disjoint (Circle.exp '' Ioo s t) (Circle.exp '' Ioo t (s + 2 * Real.pi)) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨c, hc, rfl⟩ ⟨d, hd, hdc⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hdc
    have h1 : (0 : ℝ) < m := pos_of_mul_pos_left (b := 2 * Real.pi) (by linarith [hc.2, hd.1])
      Real.two_pi_pos.le
    have h2 : (m : ℝ) < 1 := by
      by_contra h
      nlinarith [hc.1, hd.2, Real.two_pi_pos]
    have h1' : 0 < m := by exact_mod_cast h1
    have h2' : m < 1 := by exact_mod_cast h2
    omega
  have harc : ∀ c d : ℝ, IsPreconnected (Circle.exp '' Icc c d) := fun c d =>
    isPreconnected_Icc.image _ Circle.exp.continuous.continuousOn
  have hs : Circle.exp (s + 2 * Real.pi) ∉ A := by rwa [Circle.periodic_exp s]
  rcases hA.subset_or_subset (hopen s t) (hopen t (s + 2 * Real.pi)) hdisj fun w hw => by
    obtain ⟨v, hv, rfl⟩ := hlift s w
    rcases lt_trichotomy v t with h | rfl | h
    exacts [.inl ⟨v, ⟨hv.1.lt_of_ne fun h => hx (h ▸ hw), h⟩, rfl⟩, absurd hw hy,
      .inr ⟨v, ⟨h, hv.2⟩, rfl⟩] with h | h
  · refine ⟨Circle.exp '' Icc t (s + 2 * Real.pi), ?_, ⟨_, ⟨ht.2.le, le_rfl⟩,
      Circle.periodic_exp s⟩, ⟨t, ⟨le_rfl, ht.2.le⟩, rfl⟩, harc _ _⟩
    rintro _ ⟨v, hv, rfl⟩ hvA
    exact Set.disjoint_left.1 hdisj (h hvA) ⟨v, ⟨hv.1.lt_of_ne fun e => hy (e ▸ hvA),
      hv.2.lt_of_ne fun e => hs (e ▸ hvA)⟩, rfl⟩
  · refine ⟨Circle.exp '' Icc s t, ?_, ⟨s, ⟨le_rfl, ht.1⟩, rfl⟩, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩,
      harc _ _⟩
    rintro _ ⟨v, hv, rfl⟩ hvA
    exact Set.disjoint_left.1 hdisj ⟨v, ⟨hv.1.lt_of_ne fun e => hx (e ▸ hvA),
      hv.2.lt_of_ne fun e => hy (e ▸ hvA)⟩, rfl⟩ (h hvA)

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [T2Space N] (P : ColourPattern N)
  {p : W → N}

/-- A component of what the discs leave that touches a shaded disc is a square with its left side
on that disc. -/
theorem exists_square_component (hN : IsTopologicalManifold 3 N) {f : P.Face}
    (hf : P.colour f = true) {x : N} (hx : x ∈ P.rest) (hxf : x ∈ P.face f) :
    ∃ q : I × I → N, IsEmbedding q ∧ range q ⊆ boundary 3 N ∧
      (∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      (∀ t, q (0, t) ∈ P.face f) ∧ connectedComponentIn P.rest x = range q := by
  rcases P.rest_component hN hx with ⟨hd, -⟩ | ⟨q, hq, hb, hs, hC⟩
  · exact absurd hxf ((hd f).notMem_of_mem_left
      (mem_connectedComponentIn (P.rest_subset_boundary hN hx)))
  obtain ⟨s, rfl⟩ : x ∈ range q := hC ▸ mem_connectedComponentIn hx
  obtain ⟨l, l', -, -, hl, hl', -, -, -, -, hL, hR, -, -⟩ := P.exists_square_faces hq hb hs
  obtain ⟨a, b⟩ := s
  rcases (hs (a, b)).1.1 ⟨f, hf, hxf⟩ with h | h <;> dsimp only at h <;> subst h
  · obtain rfl : l = f := P.face_injective (hl.trans hf.symm) (hL b) hxf
    exact ⟨q, hq, hb, hs, hL, hC⟩
  · obtain rfl : l' = f := P.face_injective (hl'.trans hf.symm) (hR b) hxf
    refine ⟨q ∘ Prod.map unitInterval.symm id,
      hq.comp (unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl I)).isEmbedding,
      (range_comp_subset_range _ _).trans hb, fun s' => ?_, fun t => by simpa using hR t, ?_⟩
    · obtain ⟨h1, h2⟩ := hs (unitInterval.symm s'.1, s'.2)
      exact ⟨h1.trans (by simp [or_comm]), h2⟩
    · rw [hC]
      exact ((unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl I)).surjective.range_comp
        q).symm

omit [T2Space N] in
/-- The components of what the discs leave are open in it. -/
theorem exists_nbhd_subset_component (hN : IsTopologicalManifold 3 N) {x : N} (hx : x ∈ P.rest) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ∩ P.rest ⊆ connectedComponentIn P.rest x := by
  obtain ⟨U, hU, hxU, hc⟩ := P.exists_nbhd_isPreconnected_offDiscs hN x
  exact ⟨U, hU, hxU, hU.inter_closure.trans (hc.closure.subset_connectedComponentIn
    (hU.inter_closure ⟨hxU, hx⟩) (closure_mono inter_subset_right))⟩

/-- **The square between two plain discs** next to a shaded disc. -/
theorem exists_square_between (hN : IsTopologicalManifold 3 N) {f a b : P.Face}
    (hf : P.colour f = true) (ha : P.colour a = false) (hb : P.colour b = false) (hab : a ≠ b)
    (hfa : (P.face f ∩ P.face a).Nonempty) (hfb : (P.face f ∩ P.face b).Nonempty) :
    ∃ q : I × I → N, IsEmbedding q ∧ range q ⊆ boundary 3 N ∧
      (∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧
      (∀ t, q (0, t) ∈ P.face f) ∧ (∃ t, q (0, t) ∈ P.face a) ∧ ∃ t, q (0, t) ∈ P.face b := by
  by_contra! hno
  have := P.finite_face
  obtain ⟨r, hr, hrf, hrim, hcoord⟩ := P.exists_rim hf
  set T := {h | P.colour h = false ∧ (P.face f ∩ P.face h).Nonempty}
  have hT3 : T.ncard = 3 := P.ncard_shaded f hf
  obtain ⟨h, hhT, hha, hhb⟩ : ∃ h ∈ T, h ≠ a ∧ h ≠ b := by
    by_contra! hc
    have h3 := ncard_le_ncard (show T ⊆ {a, b} from fun h hh =>
      (em (h = a)).imp id (hc h hh)) (toFinite _)
    rw [hT3] at h3
    exact absurd (h3.trans (ncard_insert_le a {b})) (by simp)
  have hT : ∀ g ∈ T, g = a ∨ g = b ∨ g = h := fun g hg => by
    have h4 : ({a, b, h} : Set P.Face).ncard = 3 :=
      ncard_eq_three.2 ⟨a, b, h, hab, hha.symm, hhb.symm, rfl⟩
    have h5 : ({a, b, h} : Set P.Face) = T := eq_of_subset_of_ncard_le
      (by simp [insert_subset_iff, T, ha, hb, hfa, hfb, hhT.1, hhT.2]) (by rw [h4, hT3])
      (toFinite _)
    rw [← h5] at hg
    simpa using hg
  -- the points of the rim whose square touches the plain disc `g` at `f`
  set Z : P.Face → Set N := fun g => {x | x ∈ range r ∧ x ∈ P.rest ∧
    (connectedComponentIn P.rest x ∩ (P.face f ∩ P.face g)).Nonempty}
  have hZc : ∀ g, IsClosed (Z g) := fun g => isClosed_of_closure_subset fun x hx => by
    have hxr : x ∈ range r := closure_minimal (fun y hy => hy.1)
      (isCompact_range hr.continuous).isClosed hx
    have hxR : x ∈ P.rest := closure_minimal (fun y hy => hy.2.1) isClosed_closure hx
    obtain ⟨U, hU, hxU, hUR⟩ := exists_nbhd_subset_component P hN hxR
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hU hxU
    refine ⟨hxr, hxR, ?_⟩
    rw [connectedComponentIn_eq (hUR ⟨hyU, hy.2.1⟩)]
    exact hy.2.2
  have hboth : ∀ x, x ∈ Z a → x ∉ Z b := by
    rintro x ⟨hxr, hxR, y, hy, hyf, hya⟩ ⟨-, -, z, hz, hzf, hzb⟩
    obtain ⟨q, hq, hqb, hs, hL, hC⟩ := exists_square_component P hN hf hxR (hrf hxr)
    obtain ⟨l, l', -, -, hl, hl', -, -, hll, -, hL', hR', -, -⟩ := P.exists_square_faces hq hqb hs
    obtain rfl : l = f := P.face_injective (hl.trans hf.symm) (hL' 0) (hL 0)
    have hside : ∀ y ∈ range q, y ∈ P.face l → ∃ t, q (0, t) = y := by
      rintro _ ⟨⟨s, t⟩, rfl⟩ hst
      rcases (hs (s, t)).1.1 ⟨l, hl, hst⟩ with e | e <;> dsimp only at e <;> subst e
      · exact ⟨t, rfl⟩
      · exact absurd (P.face_injective (hl.trans hl'.symm) hst (hR' t)) hll
    obtain ⟨t, rfl⟩ := hside y (hC ▸ hy) hyf
    obtain ⟨t', rfl⟩ := hside z (hC ▸ hz) hzf
    exact hno q hq hqb hs hL ⟨t, hya⟩ t' hzb
  have hsplit : ∀ x ∈ range r, x ∈ P.rest → x ∈ Z a ∨ x ∈ Z b := fun x hxr hxR => by
    obtain ⟨q, hq, hqb, hs, hL, hC⟩ := exists_square_component P hN hf hxR (hrf hxr)
    obtain ⟨-, -, g, g', -, -, hg, hg', -, hgg, -, -, hB, hT'⟩ := P.exists_square_faces hq hqb hs
    have hmem : ∀ {i t}, q (0, t) ∈ P.face i → x ∈ Z i := fun {i t} hi =>
      ⟨hxr, hxR, q (0, t), hC ▸ mem_range_self _, hL t, hi⟩
    rcases hT g ⟨hg, _, hL 0, hB 0⟩ with rfl | rfl | rfl
    · exact Or.inl (hmem (hB 0))
    · exact Or.inr (hmem (hB 0))
    · rcases hT g' ⟨hg', _, hL 1, hT' 0⟩ with rfl | rfl | rfl
      exacts [Or.inl (hmem (hT' 0)), Or.inr (hmem (hT' 0)), absurd rfl hgg]
  -- the rim without the third arc is covered by two disjoint closed sets
  have hAr : ∀ {g}, P.colour g = false → P.face f ∩ P.face g ⊆ range r :=
    fun {g} hg x hx => hrim x hx.1 (Or.inl (P.mem_colourSet.2 ⟨g, hg, hx.2⟩))
  have hVc : ∀ g, IsClosed (P.face f ∩ P.face g ∪ Z g) := fun g =>
    ((P.isClosed_face f).inter (P.isClosed_face g)).union (hZc g)
  have hself : ∀ {g}, P.colour g = false → ∀ x ∈ P.face f ∩ P.face g, x ∈ P.rest → x ∈ Z g :=
    fun hg x hx hxR => ⟨hAr hg hx, hxR, x, mem_connectedComponentIn hxR, hx⟩
  obtain ⟨α, hα, hαr⟩ := P.inter_arc f h (by simp [hf, hhT.1]) hhT.2
  have hpre : IsPreconnected (r ⁻¹' (P.face f ∩ P.face h)) :=
    hr.isInducing.isPreconnected_image.1 (by
      rw [image_preimage_eq_of_subset (hAr hhT.1), ← hαr]
      exact isPreconnected_range hα.continuous)
  have hdisj : ∀ {g}, P.colour g = false → h ≠ g → ∀ x ∈ P.face f ∩ P.face g,
      ∃ u ∈ (r ⁻¹' (P.face f ∩ P.face h))ᶜ, r u = x := fun {g} hg hne x hx => by
    obtain ⟨u, rfl⟩ := hAr hg hx
    exact ⟨u, fun hu => hne (P.face_injective (hhT.1.trans hg.symm) hu.2 hx.2), rfl⟩
  obtain ⟨xa, hxa⟩ := hfa
  obtain ⟨xb, hxb⟩ := hfb
  obtain ⟨_, ⟨u, -, rfl⟩, hua, hub⟩ := isPreconnected_closed_iff.1
    ((isPreconnected_compl hpre).image r hr.continuous.continuousOn) _ _ (hVc a) (hVc b)
    (by
      rintro _ ⟨u, hu, rfl⟩
      by_cases hup : r u ∈ P.colourSet false
      · obtain ⟨g, hg, hug⟩ := P.mem_colourSet.1 hup
        rcases hT g ⟨hg, _, hrf (mem_range_self u), hug⟩ with rfl | rfl | rfl
        exacts [Or.inl (Or.inl ⟨hrf (mem_range_self u), hug⟩),
          Or.inr (Or.inl ⟨hrf (mem_range_self u), hug⟩),
          absurd ⟨hrf (mem_range_self u), hug⟩ hu]
      · obtain ⟨φ, hφ, huφ⟩ := P.exists_isColourChart (r u)
        exact (hsplit _ (mem_range_self u) ((mem_rest_iff hφ hN huφ).2
          (hcoord _ (mem_range_self u) hup φ hφ huφ))).imp Or.inr Or.inr)
    ⟨xa, hdisj ha hha xa hxa, Or.inl hxa⟩ ⟨xb, hdisj hb hhb xb hxb, Or.inl hxb⟩
  rcases hua with hua | hua <;> rcases hub with hub | hub
  · exact hab (P.face_injective (ha.trans hb.symm) hua.2 hub.2)
  · exact hboth _ (hself ha _ hua hub.2.1) hub
  · exact hboth _ hua (hself hb _ hub hua.2.1)
  · exact hboth _ hua hub

/-- **The opposite disc.** Two neighbours of a shaded lifted disc have exactly one further
neighbour in common. -/
theorem existsUnique_opposite [PreconnectedSpace W] (hN : IsTopologicalManifold 3 N)
    (hp : IsCoveringMap p) {v a b : P.LiftedFace p} (hv : P.colour v.1.1 = true)
    (hva : (P.faceGraph p).Adj v a) (hvb : (P.faceGraph p).Adj v b) (hab : a ≠ b) :
    ∃! v', v' ≠ v ∧ (P.faceGraph p).Adj v' a ∧ (P.faceGraph p).Adj v' b := by
  have hplain : ∀ {u}, (P.faceGraph p).Adj v u → P.colour u.1.1 = false := fun h =>
    eq_false_of_ne_true fun e => h.1 (hv.trans e.symm)
  have hmeet : ∀ {u}, (P.faceGraph p).Adj v u → (P.face v.1.1 ∩ P.face u.1.1).Nonempty :=
    fun {u} h => by
      obtain ⟨w, h1, h2⟩ := h.2
      exact ⟨p w, v.mem_face h1, u.mem_face h2⟩
  obtain ⟨q, hq, hb, hs, hL, ⟨s, hqa⟩, t, hqb⟩ := exists_square_between P hN hv (hplain hva)
    (hplain hvb) (fun e => hab ((LiftedFace.bijOn_neighbours hp v).injOn hva hvb e)) (hmeet hva)
    (hmeet hvb)
  obtain ⟨w, hw, hwq⟩ := (v.bijOn hp).surjOn (hL 0)
  obtain ⟨Q, hQ, x, hxw⟩ := exists_lift_square hp hq.continuous
    (show p w ∈ range q from ⟨(0, 0), hwq.symm⟩)
  have hpQ : ∀ s, p (Q s) = q s := congrFun hQ
  obtain rfl : x = (0, 0) := hq.injective (by rw [← hpQ, hxw, hwq])
  subst hQ
  obtain ⟨v₁, v', a₁, b₁, hv₁, hv', ha₁, hb₁, hvv, hac, hva₁, hvb₁, hv'a, hv'b, hvQ, -, haQ, hbQ⟩ :=
    P.exists_lifted_square_faces Q.continuous hq hb hs
  obtain rfl : v₁ = v := LiftedFace.eq_of_mem
    (P.face_injective (hv₁.trans hv.symm) (v₁.mem_face (hvQ 0)) (hL 0)) (hvQ 0) (hxw ▸ hw)
  have key : ∀ {u s}, (P.faceGraph p).Adj v₁ u → p (Q (0, s)) ∈ P.face u.1.1 → u = a₁ ∨ u = b₁ := by
    intro u s hu hs'
    rcases (hs (0, s)).2.1 ⟨_, hplain hu, hs'⟩ with e | e <;> dsimp only at e <;> subst e
    · exact Or.inl ((LiftedFace.bijOn_neighbours hp v₁).injOn hu hva₁
        (P.face_injective ((hplain hu).trans ha₁.symm) hs' (a₁.mem_face (haQ 0))))
    · exact Or.inr ((LiftedFace.bijOn_neighbours hp v₁).injOn hu hvb₁
        (P.face_injective ((hplain hu).trans hb₁.symm) hs' (b₁.mem_face (hbQ 0))))
  have hadj : ∀ {u}, u = a₁ ∨ u = b₁ → (P.faceGraph p).Adj v' u := by
    rintro _ (rfl | rfl)
    exacts [hv'a, hv'b]
  refine ⟨v', ⟨hvv.symm, hadj (key hva hqa), hadj (key hvb hqb)⟩, fun v'' hv'' => ?_⟩
  by_contra hne
  have h2 := (P.isMedialGraph_faceGraph hp).ncard_common a b hab (hplain hva) (hplain hvb)
  have h3 : ({v₁, v', v''} : Set (P.LiftedFace p)).encard = 3 :=
    encard_eq_three.2 ⟨v₁, v', v'', hvv, hv''.1.symm, fun e => hne e.symm, rfl⟩
  have h4 := (encard_le_encard (show ({v₁, v', v''} : Set (P.LiftedFace p)) ⊆
    {v | (P.faceGraph p).Adj v a ∧ (P.faceGraph p).Adj v b} by
      rintro _ (rfl | rfl | rfl)
      exacts [⟨hva, hvb⟩, ⟨hadj (key hva hqa), hadj (key hvb hqb)⟩, hv''.2])).trans h2
  rw [h3] at h4
  exact absurd h4 (by decide)

end Canon.CirclePattern

end
