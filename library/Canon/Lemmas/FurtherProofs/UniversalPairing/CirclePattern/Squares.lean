/-
Squares at every pair of discs of a colour pattern that meet.
-/
import Canon.Lemmas.Manifold3.ColourCover.LiftedQuad

/-!
# Squares at the discs of a colour pattern

A point of a disc in the closure of what the discs leave of the boundary lies in a square.  Two
discs of different colours that meet have such a point in common, so two adjacent lifted discs lie
in a square of the graph of lifted discs, and a plain disc meets a shaded one as soon as another
disc lies in the same component of the boundary.

## Main results

* `Canon.CirclePattern.exists_square_of_mem_rest`
* `Canon.CirclePattern.exists_isMedialSquare_of_adj`
* `Canon.CirclePattern.exists_adj_liftedFace`
-/

noncomputable section

open Set Topology TopManifold Metric Manifold3 Manifold3.ColourPattern
open scoped unitInterval

namespace Canon.CirclePattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] [T2Space N] (P : ColourPattern N)
  {p : W → N}

/-- **A point of a disc next to the rest of the boundary lies in a square.** -/
theorem exists_square_of_mem_rest (hN : IsTopologicalManifold 3 N) {f : P.Face} {x : N}
    (hxf : x ∈ P.face f) (hx : x ∈ P.rest) :
    ∃ q : I × I → N, IsEmbedding q ∧ range q ⊆ boundary 3 N ∧
      (∀ s, ((∃ f, P.colour f = true ∧ q s ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
        ((∃ f, P.colour f = false ∧ q s ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1)) ∧ x ∈ range q := by
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isColourChart x
  have h20 := (mem_rest_iff hφ hN hxφ).1 hx
  -- a segment of the third side leaves `x` for the inside of a square
  let γ : ℝ → EuclideanQuadrant 3 := fun t =>
    ⟨!₂[(φ x).1 0 + |t|, (φ x).1 1 + |t|, 0], fun i => by
      fin_cases i
      exacts [add_nonneg ((φ x).2 0) (abs_nonneg _), add_nonneg ((φ x).2 1) (abs_nonneg _),
        le_rfl]⟩
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = φ x := by
    apply EuclideanQuadrant.ext
    ext i
    fin_cases i <;> simp [γ, h20]
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (φ.open_target.preimage hγ) 0
    (show γ 0 ∈ φ.target from hγ0 ▸ φ.map_source hxφ)
  set γ' : ℝ → N := fun t => φ.symm (γ t)
  have hc : ContinuousOn γ' (ball 0 ε) :=
    φ.continuousOn_symm.comp hγ.continuousOn fun t ht => hsub ht
  have hx0 : γ' 0 = x := by rw [show γ' 0 = φ.symm (γ 0) from rfl, hγ0, φ.left_inv hxφ]
  have hsrc : ∀ t ∈ ball (0 : ℝ) ε, γ' t ∈ φ.source := fun t ht => φ.map_target (hsub ht)
  have hright : ∀ t ∈ ball (0 : ℝ) ε, φ (γ' t) = γ t := fun t ht => φ.right_inv (hsub ht)
  have hbd : ∀ t ∈ ball (0 : ℝ) ε, γ' t ∈ boundary 3 N := fun t ht =>
    (hN.mem_boundary_iff _).2 fun ⟨e, he⟩ =>
      exists_coord_eq_zero_of_not_interior φ e (hsrc t ht) he 2 (by simp [hright t ht, γ])
  set K := Ioo (0 : ℝ) ε
  have hK : K ⊆ ball (0 : ℝ) ε := fun t ht => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2
  have hoff : ∀ t ∈ K, ∀ b, γ' t ∉ P.colourSet b := fun t ht b hb => by
    rw [hφ _ (hsrc t (hK ht)) b, hright t (hK ht)] at hb
    have h0 := (φ x).2 0
    have h1 := (φ x).2 1
    have h2 := abs_pos_of_pos ht.1
    cases b <;> simp [γ, sideCoord] at hb <;> linarith
  have hε2 : ε / 2 ∈ K := ⟨half_pos hε, half_lt_self hε⟩
  rcases P.exists_square (γ' (ε / 2)) (hbd _ (hK hε2))
      (fun g hg => hoff _ hε2 (P.colour g) (P.mem_colourSet.2 ⟨g, rfl, hg⟩)) with
    hdisj | ⟨q, hq, hb, ⟨s₀, hs₀⟩, hs⟩
  · have hIcc : IsPreconnected (γ' '' Icc 0 (ε / 2)) :=
      isPreconnected_Icc.image _ (hc.mono fun t ht => by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2])
    refine absurd hxf ((hdisj f).notMem_of_mem_left (hIcc.subset_connectedComponentIn
      ⟨ε / 2, ⟨(half_pos hε).le, le_rfl⟩, rfl⟩ ?_ ⟨0, ⟨le_rfl, (half_pos hε).le⟩, hx0⟩))
    rintro _ ⟨t, ht, rfl⟩
    exact hbd t (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]; linarith [ht.2])
  -- the square holds the whole segment, hence its end
  have hqc : IsClosed (range q) := (isCompact_range hq.continuous).isClosed
  set A := {t ∈ K | γ' t ∈ range q}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun t ⟨htK, s, hst⟩ => by
    have hsφ : q s ∈ φ.source := hst ▸ hsrc t (hK htK)
    have he := eventually_mem_square P hφ hq hb hs hsφ (hst ▸ hoff t htK true)
      (hst ▸ hoff t htK false)
    rw [hst, hright t (hK htK)] at he
    filter_upwards [isOpen_Ioo.mem_nhds htK,
      (show ContinuousAt (fun t' : ℝ => (⟨(γ t').1 0, (γ t').1 1⟩ : ℂ)) t from
        (Complex.equivRealProdCLM.symm.continuous.comp
          (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp hγ)).prodMk
            ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp hγ)))).continuousAt)
        he] with t' ht' h'
    exact ⟨ht', h' (γ t') rfl rfl (by simp [γ])⟩
  have hKA : K ⊆ A := by
    refine isPreconnected_Ioo.subset_left_of_subset_union (u := A) (v := {t ∈ K | γ' t ∉ range q})
      hA ?_ (disjoint_left.2 fun t h h' => h'.2 h.2)
      (fun t ht => (em (γ' t ∈ range q)).imp (⟨ht, ·⟩) (⟨ht, ·⟩))
      ⟨ε / 2, hε2, hε2, s₀, hs₀⟩
    exact (hc.mono hK).isOpen_inter_preimage isOpen_Ioo hqc.isOpen_compl
  refine ⟨q, hq, hb, hs, ?_⟩
  have hcl : (0 : ℝ) ∈ closure K := by rw [closure_Ioo hε.ne]; exact ⟨le_rfl, hε.le⟩
  have h := ((hc 0 (mem_ball_self hε)).mono (hK)).mem_closure_image hcl
  rw [hx0] at h
  exact hqc.closure_subset_iff.2 (image_subset_iff.2 fun t ht => (hKA ht).2) h

/-- Two discs of different colours that meet have a common point next to the rest. -/
theorem exists_mem_inter_rest (hN : IsTopologicalManifold 3 N) {f g : P.Face}
    (hf : P.colour f = true) (hg : P.colour g = false) (h : (P.face f ∩ P.face g).Nonempty) :
    ∃ x ∈ P.face f ∩ P.face g, x ∈ P.rest := by
  have := P.finite_face
  obtain ⟨r, hr, hrf, hrim, hr2⟩ := P.exists_rim hf
  by_contra! hc
  set K := ⋃ k ∈ {k | k ≠ g ∧ P.colour k = false}, P.face k
  have hK : IsClosed K := (toFinite _).isClosed_biUnion fun k _ => P.isClosed_face k
  obtain ⟨x, hx, hxg, hxK⟩ := exists_mem_range_notMem hr
    ((P.isClosed_face f).inter (P.isClosed_face g))
    (hK.union (isClosed_closure (s := boundary 3 N \ (P.colourSet true ∪ P.colourSet false))))
    (disjoint_left.2 fun y hy hy' => hy'.elim (fun hyK => by
      obtain ⟨k, ⟨hk, hk'⟩, hyk⟩ := mem_iUnion₂.1 hyK
      exact hk (P.face_injective (hk'.trans hg.symm) hyk hy.2)) (hc y hy))
    (by
      obtain ⟨y, hy⟩ := h
      exact ⟨y, hrim y hy.1 (.inl (P.mem_colourSet.2 ⟨g, hg, hy.2⟩)), hy⟩)
    (by
      obtain ⟨k, ⟨hk, y, hy⟩, hkg⟩ := exists_ne_of_one_lt_ncard
        (show 1 < {k | P.colour k = false ∧ (P.face f ∩ P.face k).Nonempty}.ncard by
          rw [P.ncard_shaded f hf]; norm_num) g
      exact ⟨y, hrim y hy.1 (.inl (P.mem_colourSet.2 ⟨k, hk, hy.2⟩)),
        .inl (mem_biUnion (show k ∈ {k | k ≠ g ∧ P.colour k = false} from ⟨hkg, hk⟩) hy.2)⟩)
  obtain ⟨φ, hφ, hxφ⟩ := P.exists_isColourChart x
  refine hxK (.inr ((mem_rest_iff hφ hN hxφ).2 (hr2 x hx (fun hxp => ?_) φ hφ hxφ)))
  obtain ⟨k, hk, hxk⟩ := P.mem_colourSet.1 hxp
  by_cases hkg : k = g
  · exact hxg ⟨hrf hx, hkg ▸ hxk⟩
  · exact hxK (.inl (mem_biUnion (show k ∈ {k | k ≠ g ∧ P.colour k = false} from ⟨hkg, hk⟩) hxk))

/-- **Adjacent lifted discs lie in a square.** -/
theorem exists_isMedialSquare_of_adj (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p)
    {a v : P.LiftedFace p} (h : (P.faceGraph p).Adj a v) (ha : P.colour a.1.1 = false) :
    ∃ c v', IsMedialSquare (P.faceGraph p) (LiftedFace.colour P) a c v v' := by
  have hv : P.colour v.1.1 = true := Bool.eq_true_of_not_eq_false fun e => h.1 (ha.trans e.symm)
  obtain ⟨β, -, hβ, -, hpβ⟩ := LiftedFace.exists_arc hp h
  obtain ⟨x, hx, hxr⟩ := exists_mem_inter_rest P hN hv ha (by
    obtain ⟨w, hwa, hwv⟩ := h.2
    exact ⟨p w, v.mem_face hwv, a.mem_face hwa⟩)
  obtain ⟨t, rfl⟩ : x ∈ range (p ∘ β) := hpβ.symm ▸ hx.symm
  have hw : β t ∈ a.1.2 ∩ v.1.2 := hβ ▸ mem_range_self t
  obtain ⟨q, hq, hb, hs, hxq⟩ := exists_square_of_mem_rest P hN hx.1 hxr
  obtain ⟨Q, rfl, s, hsw⟩ := exists_lift_square hp hq.continuous hxq
  obtain ⟨v₁, v₂, a₁, a₂, hv₁, hv₂, ha₁, ha₂, hvv, haa, h11, h12, h21, h22, hL, hR, hB, hT⟩ :=
    P.exists_lifted_square_faces Q.continuous hq hb hs
  rw [← hsw] at hw
  have hsv := (hs s).1.1 ⟨v.1.1, hv, v.mem_face hw.2⟩
  have hsa := (hs s).2.1 ⟨a.1.1, ha, a.mem_face hw.1⟩
  obtain ⟨s, t'⟩ := s
  have hav : (a = a₁ ∨ a = a₂) ∧ (v = v₁ ∨ v = v₂) := by
    refine ⟨hsa.imp (fun e => ?_) fun e => ?_, hsv.imp (fun e => ?_) fun e => ?_⟩ <;>
      simp only at e <;> subst e
    exacts [LiftedFace.eq_of_mem_of_colour (ha.trans ha₁.symm) hw.1 (hB s),
      LiftedFace.eq_of_mem_of_colour (ha.trans ha₂.symm) hw.1 (hT s),
      LiftedFace.eq_of_mem_of_colour (hv.trans hv₁.symm) hw.2 (hL t'),
      LiftedFace.eq_of_mem_of_colour (hv.trans hv₂.symm) hw.2 (hR t')]
  rcases hav with ⟨rfl | rfl, rfl | rfl⟩
  exacts [⟨a₂, v₂, haa, hvv, ha₁, ha₂, hv₁, hv₂, h11.symm, h21.symm, h12.symm, h22.symm⟩,
    ⟨a₂, v₁, haa, hvv.symm, ha₁, ha₂, hv₂, hv₁, h21.symm, h11.symm, h22.symm, h12.symm⟩,
    ⟨a₁, v₂, haa.symm, hvv, ha₂, ha₁, hv₁, hv₂, h12.symm, h22.symm, h11.symm, h21.symm⟩,
    ⟨a₁, v₁, haa.symm, hvv.symm, ha₂, ha₁, hv₂, hv₁, h22.symm, h12.symm, h21.symm, h11.symm⟩]

/-- **A plain disc meets a shaded one** when its component of the boundary does. -/
theorem exists_face_inter_nonempty (hN : IsTopologicalManifold 3 N) {f g : P.Face}
    (hf : P.colour f = true) (hg : P.colour g = false) {x : N} (hx : x ∈ P.face g)
    (hxf : (connectedComponentIn (boundary 3 N) x ∩ P.face f).Nonempty) :
    ∃ k, P.colour k = true ∧ (P.face k ∩ P.face g).Nonempty := by
  have := P.finite_face
  by_contra! hc
  set K := ⋃ k ∈ {k | k ≠ g}, P.face k
  have hK : IsClosed K := (toFinite _).isClosed_biUnion fun k _ => P.isClosed_face k
  have hmem : ∀ {k y}, k ≠ g → y ∈ P.face k → y ∈ K := fun {k y} hk hy =>
    mem_biUnion (show k ∈ {k | k ≠ g} from hk) hy
  -- some point of the disc is next to the rest, so it lies in a square
  obtain ⟨y, -, hyg, hyK⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := boundary 3 N) (x := x)) (P.face g) (K ∪ P.rest)
    (P.isClosed_face g) (hK.union isClosed_closure)
    (fun z hz => by
      by_cases hz' : z ∈ P.colourSet true ∪ P.colourSet false
      · obtain ⟨k, hk⟩ : ∃ k, z ∈ P.face k := by
          rcases hz' with h | h <;> obtain ⟨k, -, hk⟩ := P.mem_colourSet.1 h <;> exact ⟨k, hk⟩
        rcases eq_or_ne k g with rfl | e
        exacts [.inl hk, .inr (.inl (hmem e hk))]
      · exact .inr (.inr (subset_closure ⟨connectedComponentIn_subset _ _ hz, hz'⟩)))
    ⟨x, mem_connectedComponentIn (P.face_subset g hx), hx⟩
    (hxf.mono (inter_subset_inter_right _ fun z hz => .inl (hmem (by
      rintro rfl
      exact absurd (hf.symm.trans hg) (by decide)) hz)))
  have hyr : y ∈ P.rest := hyK.resolve_left fun h => by
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 h
    rcases hkc : P.colour k with _ | _
    · exact hk (P.face_injective (hkc.trans hg.symm) hyk hyg)
    · exact (hc k hkc).subset ⟨hyk, hyg⟩
  obtain ⟨q, hq, hb, hs, s, rfl⟩ := exists_square_of_mem_rest P hN hyg hyr
  obtain ⟨k, -, l, l', hk, -, hl, hl', -, -, hL, -, hB, hT⟩ := P.exists_square_faces hq hb hs
  obtain ⟨s, t⟩ := s
  rcases (hs _).2.1 ⟨g, hg, hyg⟩ with h | h <;> simp only at h <;> subst h
  · exact (hc k hk).subset ⟨hL 0, P.face_injective (hl.trans hg.symm) (hB s) hyg ▸ hB 0⟩
  · exact (hc k hk).subset ⟨hL 1, P.face_injective (hl'.trans hg.symm) (hT s) hyg ▸ hT 0⟩

/-- **Every lifted disc has a neighbour** when each boundary component with a disc has a shaded
one. -/
theorem exists_adj_liftedFace (hN : IsTopologicalManifold 3 N) (hp : IsCoveringMap p)
    (hsh : ∀ g, ∀ x ∈ P.face g, ∃ f, P.colour f = true ∧
      (connectedComponentIn (boundary 3 N) x ∩ P.face f).Nonempty) (u : P.LiftedFace p) :
    ∃ v, (P.faceGraph p).Adj u v := by
  rcases hu : P.colour u.1.1 with _ | _
  · obtain ⟨w, hw⟩ := u.isConnected.nonempty
    obtain ⟨f, hf, hxf⟩ := hsh u.1.1 (p w) (u.mem_face hw)
    obtain ⟨k, hk, hku⟩ := exists_face_inter_nonempty P hN hf hu (u.mem_face hw) hxf
    obtain ⟨v, hv, -⟩ := (LiftedFace.bijOn_neighbours hp u).surjOn
      (show k ∈ _ from ⟨by simp [hu, hk], inter_comm (P.face k) _ ▸ hku⟩)
    exact ⟨v, hv⟩
  · exact nonempty_of_ncard_ne_zero (s := {v | (P.faceGraph p).Adj u v})
      (by rw [LiftedFace.ncard_neighbours hp hu]; norm_num)

end Canon.CirclePattern

end
