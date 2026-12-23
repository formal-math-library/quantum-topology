/-
The state sum of an H-triangulation as contractions on its complex.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.CategorySymbols
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ComplexContraction
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.FaceBases

/-!
# The state sum as a sum of contractions

A direction of the edges gives every edge of the complex a tail, and then the labelled graphs of
the complex are those of the state sum. Dual bases at the faces are a dual system at the frames,
so the state sum is the sum over the labels of the weighted contractions, whatever bases are
used.

## Main definitions

* `SpineCalculus.tailVertex`: the tail of an edge.
* `SpineCalculus.sideFamily`: the family of a basis vector at a vertex of a tetrahedron.

## Main results

* `SpineCalculus.labelling_eq`: the labelled graphs agree.
* `SpineCalculus.stateSum_eq_sum_labelledContraction`.
-/

open CategoryTheory MonoidalCategory TuraevViro PivotalCategoryB TetrahedralLabelling
open scoped Manifold Classical

universe w₁ w v u

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] {L : Set M} (H : HTriangulation M L)
  (ε : H.EdgeDirection)

/-- Whether one representative of an edge is directed away from a point. -/
def IsTailAt (p : H.tri.Tet × TetEdge) (v : cornerSet H) : Prop :=
  ∃ a ∈ p.2.1, ∃ b ∈ p.2.1,
    a ≠ b ∧ cornerPoint H.quasiRegular p.1 a = v ∧ ε.forward p.1 a b = true

/-- Glued representatives are directed away from the same point. -/
theorem isTailAt_eq {p q : H.tri.Tet × TetEdge} (h : H.tri.EdgeStep p q) :
    IsTailAt H ε p = IsTailAt H ε q := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  funext v
  simp only [IsTailAt]
  rw [h4, h3, h1]
  refine propext ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, hab, hv, hf⟩
    have ha' := ne_of_mem_of_not_mem ha h2
    have hb' := ne_of_mem_of_not_mem hb h2
    refine ⟨_, Finset.mem_image_of_mem _ ha, _, Finset.mem_image_of_mem _ hb,
      (H.tri.perm f).injective.ne hab, ?_, ?_⟩
    · rw [cornerPoint_perm H.quasiRegular f ha', hv]
    · rw [ε.forward_perm f a b ha' hb', hf]
  · rintro ⟨a', hia, b', hib, hab, hv, hf⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hia
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hib
    have ha' := ne_of_mem_of_not_mem ha h2
    have hb' := ne_of_mem_of_not_mem hb h2
    rw [cornerPoint_perm H.quasiRegular f ha'] at hv
    rw [ε.forward_perm f a b ha' hb'] at hf
    exact ⟨a, ha, b, hb, fun h => hab (congrArg _ h), hv, hf⟩

/-- An edge is directed away from a point of it when the representative is. -/
theorem quotLift_isTailAt {t : H.tri.Tet} {a b : Fin 4} (h : a ≠ b) :
    Quot.lift (IsTailAt H ε) (fun _ _ => isTailAt_eq H ε) (edgeOf H.tri t a b)
        (cornerVertex H t a) ↔ ε.forward t a b = true := by
  rw [edgeOf_eq h]
  change IsTailAt H ε (t, ⟨{a, b}, Finset.card_pair h⟩) (cornerVertex H t a) ↔ _
  have hne : cornerPoint H.quasiRegular t b ≠ cornerPoint H.quasiRegular t a :=
    (cornerPoint_injective H.quasiRegular t).ne h.symm
  simp [IsTailAt, cornerVertex, h, hne]

/-- The tail of an edge. -/
def tailVertex (e : H.tri.Edge) : cornerSet H :=
  cornerVertex H (exists_forward H ε e).choose (exists_forward H ε e).choose_spec.choose

/-- The tail is one of the ends. -/
theorem tailVertex_mem (e : H.tri.Edge) : tailVertex H ε e ∈ vertexEnds H e := by
  obtain ⟨h, -, he⟩ := (exists_forward H ε e).choose_spec.choose_spec.choose_spec
  rw [HTriangulation.edgeBetween, ← edgeOf_eq h] at he
  have hv : vertexEnds H e = _ := (congrArg (vertexEnds H) he.symm).trans (vertexEnds_edgeOf H h)
  rw [hv]
  exact Sym2.mem_mk_left _ _

/-- An edge runs on from a corner exactly when that corner is its tail. -/
theorem forward_eq_decide {t : H.tri.Tet} {a b : Fin 4} (h : a ≠ b) :
    ε.forward t a b = decide (cornerVertex H t a = tailVertex H ε (edgeOf H.tri t a b)) := by
  set e := edgeOf H.tri t a b with he
  have hT : Quot.lift (IsTailAt H ε) (fun _ _ => isTailAt_eq H ε) e (tailVertex H ε e) := by
    obtain ⟨h', hf, he'⟩ := (exists_forward H ε e).choose_spec.choose_spec.choose_spec
    rw [HTriangulation.edgeBetween, ← edgeOf_eq h'] at he'
    conv => arg 3; rw [← he']
    exact (quotLift_isTailAt H ε h').2 hf
  have hm := tailVertex_mem H ε e
  rw [he, vertexEnds_edgeOf H h, Sym2.mem_iff, ← he] at hm
  rcases hm with hm | hm
  · rw [hm] at hT ⊢
    rw [(quotLift_isTailAt H ε h).1 hT]
    simp
  · rw [hm] at hT ⊢
    rw [he, ← edgeOf_swap, quotLift_isTailAt H ε h.symm, ε.forward_swap t a b h] at hT
    have hne : cornerVertex H t a ≠ cornerVertex H t b := fun hab =>
      (cornerPoint_injective H.quasiRegular t).ne h (congrArg Subtype.val hab)
    simpa [hne] using hT

variable {C : Type u} [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {π : H.tri.Tet → Equiv.Perm (Fin 4)}
  (hπ : H.tri.IsPositiveNumbering o π)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The labelled graphs of the complex at the tails are those of the state sum. -/
theorem labelling_eq (c : H.tri.Edge → C) (t : H.tri.Tet) :
    (toTetComplex H hπ).labelling (tailVertex H ε) (tailVertex_mem H ε) c t =
      H.labelling c ε t (π t) := by
  unfold TetComplex.labelling HTriangulation.labelling
  congr 1
  funext a b h
  have hne := (π t).injective.ne (oppositeEdge_ne a b h).2.2
  refine Prod.ext (congrArg c ?_) ?_
  · exact (edgeOf_eq hne).trans rfl
  · exact (decide_eq_decide.2 Iff.rfl).trans (forward_eq_decide H ε (t := t) hne).symm

variable [PivotalCategoryB C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}
  (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d) {c : H.tri.Edge → C}
  (B : H.FaceBases k 𝒞 X d c ε π)

/-- A basis vector of a face as a family of the tetrahedron of a side at the vertex of the side,
zero at the other vertices. -/
def sideFamily (t : H.tri.Tet) (a : Fin 4) (i : ℕ) (τ : alternatingGroup (Fin 4)) :
    (H.labelling c ε t (π t)).multiplicitySpace τ :=
  if h : τ.1 0 = a ∧ i < B.dim (H.tri.side.symm (t, π t a)).1 then
    B.vec (H.tri.side.symm (t, π t a)).1 (H.tri.side.symm (t, π t a)).2 ⟨i, h.2⟩ t τ
      (by rw [h.1]; exact H.tri.side.apply_symm_apply _)
  else 0

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [MonoidalPreadditive C]
  [MonoidalLinear k C] [AddCommGroup G] in
/-- The family at a side is the basis vector. -/
theorem sideFamily_eq {f : H.tri.Face} {s : Bool} {t : H.tri.Tet} {a : Fin 4}
    (hfs : H.tri.side (f, s) = (t, π t a)) {i : ℕ} (hi : i < B.dim f)
    (τ : alternatingGroup (Fin 4)) (hτ : τ.1 0 = a) :
    sideFamily H ε B t a i τ =
      B.vec f s ⟨i, hi⟩ t τ (hfs.trans (by rw [hτ])) := by
  have key : ∀ (p : H.tri.Face × Bool) (hp : p = (f, s)) (hlt : i < B.dim p.1)
      (h : H.tri.side (p.1, p.2) = (t, π t (τ.1 0))),
      B.vec p.1 p.2 ⟨i, hlt⟩ t τ h = B.vec f s ⟨i, hi⟩ t τ (hfs.trans (by rw [hτ])) := by
    rintro p rfl hlt h
    rfl
  have hp : H.tri.side.symm (t, π t a) = (f, s) := H.tri.side.symm_apply_eq.2 hfs.symm
  rw [sideFamily, dif_pos ⟨hτ, by rw [hp]; exact hi⟩]
  exact key _ hp _ _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [AddCommGroup G] in
include k in
/-- The family at a side is symmetrised. -/
theorem isSymmetrized_sideFamily (t : H.tri.Tet) (a : Fin 4) (i : ℕ) :
    (H.labelling c ε t (π t)).IsSymmetrized (sideFamily H ε B t a i) := by
  intro τ
  unfold sideFamily
  by_cases h : τ.1 0 = a ∧ i < B.dim (H.tri.side.symm (t, π t a)).1
  · rw [dif_pos h, dif_pos ⟨(turn_mul_apply_zero τ).trans h.1, h.2⟩]
    exact B.symmetrized _ _ _ t τ _
  · rw [dif_neg h, dif_neg fun h' => h ⟨(turn_mul_apply_zero τ).symm.trans h'.1, h'.2⟩]
    exact (map_zero ((H.labelling c ε t (π t)).cyclicLinearMap (k := k) τ)).symm

/-- Three values fix a permutation of four letters. -/
theorem perm_eq_of_three : ∀ σ σ' : Equiv.Perm (Fin 4),
    σ 0 = σ' 0 → σ 1 = σ' 1 → σ 2 = σ' 2 → σ = σ' := by
  decide +kernel

variable (hL : ∀ t a b h, RelativeModular.IsGenericSimple k 𝒞 X
    ((H.labelling c ε t (π t)).edgeEnd a b h).1)
  (hco : (toTetComplex H hπ).IsCoherent fun t => H.labelling c ε t (π t))

/-- Dual bases at the faces are a dual system at the frames. -/
theorem isDualSystem_sideFamily :
    IsDualSystem (toTetComplex H hπ).side
      (TetComplex.sidePairing (K := toTetComplex H hπ) hC hL hco) B.dim
      fun t a i => sideFamily H ε B t a i (frame a) := by
  refine ⟨fun f i hi j hj => ?_, fun t a v => ?_⟩
  · set t₀ := (H.tri.side (f, false)).1
    set a₀ := (π t₀).symm (H.tri.side (f, false)).2
    have h₀ : H.tri.side (f, false) = (t₀, π t₀ a₀) :=
      Prod.ext rfl ((π t₀).apply_symm_apply _).symm
    set t₁ := (H.tri.side (f, true)).1
    set a₁ := (π t₁).symm (H.tri.side (f, true)).2
    have h₁ : H.tri.side (f, true) = (t₁, π t₁ a₁) :=
      Prod.ext rfl ((π t₁).apply_symm_apply _).symm
    have hf := TetComplex.frame_apply_zero a₀
    refine (TetComplex.sidePairing_eq_vertexPairing hC hL hco f
      (isSymmetrized_sideFamily H ε B t₀ a₀ i) (isSymmetrized_sideFamily H ε B t₁ a₁ j)
      (frame a₀) hf).trans ?_
    obtain ⟨t', τ', h', hp1, hp2, he, hval⟩ :=
      B.dual f ⟨i, hi⟩ ⟨j, hj⟩ t₀ (frame a₀) (h₀.trans (by rw [hf]))
    obtain rfl : t₁ = t' := congrArg Prod.fst h'
    set ρ := (toTetComplex H hπ).perm f
    have hρ : ∀ x, π t₁ (ρ x) = H.tri.perm f (π t₀ x) := fun x => by
      simp [ρ, t₀, t₁, Equiv.Perm.mul_def]
    have hτ' : τ' = partnerFirstEdge ρ ((toTetComplex H hπ).sign_perm f) (frame a₀) := by
      refine Subtype.ext (perm_eq_of_three _ _ ?_ ?_ ?_)
      · apply (π t₁).injective
        refine (congrArg Prod.snd h').symm.trans ?_
        simp only [partnerFirstEdge, Equiv.Perm.mul_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), hf, hρ,
          show π t₀ a₀ = (H.tri.side (f, false)).2 from (congrArg Prod.snd h₀).symm]
        exact (H.tri.perm_apex f).symm
      · apply (π t₁).injective
        simp [hp1, hρ, partnerFirstEdge]
      · apply (π t₁).injective
        simp [hp2, hρ, partnerFirstEdge]
    subst hτ'
    unfold vertexPairing
    rw [sideFamily_eq H ε B h₀ hi _ hf,
      sideFamily_eq H ε B h₁ hj _
        ((π t₁).injective ((congrArg Prod.snd h').symm.trans (congrArg Prod.snd h₁)))]
    exact hval.trans (by simp [Fin.ext_iff])
  · obtain ⟨⟨f, s⟩, hp⟩ := (toTetComplex H hπ).side.surjective (t, a)
    obtain rfl : (H.tri.side (f, s)).1 = t := congrArg Prod.fst hp
    obtain rfl : (π (H.tri.side (f, s)).1).symm (H.tri.side (f, s)).2 = a := congrArg Prod.snd hp
    have hside : H.tri.side (f, s) = ((H.tri.side (f, s)).1,
        π (H.tri.side (f, s)).1 ((π (H.tri.side (f, s)).1).symm (H.tri.side (f, s)).2)) :=
      Prod.ext rfl (Equiv.apply_symm_apply _ _).symm
    obtain ⟨z, hz, hzv⟩ := exists_symmetrized k
      (H.labelling c ε (H.tri.side (f, s)).1 (π (H.tri.side (f, s)).1)) _ v
    obtain ⟨q, hq⟩ := B.span f s (familyToSide f s z) (isSymmetrizedSide_familyToSide f s hz)
    refine ⟨fun i => if h : i < B.dim f then q ⟨i, h⟩ else 0, ?_⟩
    rw [← hp, Equiv.symm_apply_apply, Finset.sum_range]
    have hq' := hq _ (frame ((π (H.tri.side (f, s)).1).symm (H.tri.side (f, s)).2))
      (hside.trans (by rw [TetComplex.frame_apply_zero]))
    refine hzv.symm.trans (Eq.trans ?_ (hq'.trans (Finset.sum_congr rfl fun i _ => ?_)))
    · rfl
    dsimp only
    rw [dif_pos i.2, sideFamily_eq H ε B hside i.2 _ (TetComplex.frame_apply_zero _)]

include hC in
/-- The symbols contracted by dual bases at the faces give the contraction of the complex. -/
theorem sum_prod_modifiedSixJ_eq :
    ∑ r : ∀ f, Fin (B.dim f), ∏ t, (H.labelling c ε t (π t)).modifiedSixJ k
      (RelativeModular.IsGenericSimple k 𝒞 X) d (fun τ =>
        B.vec (H.tri.side.symm (t, π t (τ.1 0))).1 (H.tri.side.symm (t, π t (τ.1 0))).2 (r _) t τ
          (H.tri.side.apply_symm_apply _)) =
      TetComplex.labelledContraction (K := toTetComplex H hπ) hC hL hco := by
  rw [TetComplex.labelledContraction_eq_sum hC hL hco
    (x := fun t a i => sideFamily H ε B t a i) (isDualSystem_sideFamily H ε hπ hC B hL hco)]
  refine Finset.sum_bij' (fun r _ f => (r f : ℕ))
    (fun r hr f => ⟨r f, Finset.mem_range.1 (Fintype.mem_piFinset.1 hr f)⟩)
    (fun r _ => Fintype.mem_piFinset.2 fun f => Finset.mem_range.2 (r f).2)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) fun r _ => ?_
  refine Finset.prod_congr rfl fun t _ =>
    congrArg ((H.labelling c ε t (π t)).modifiedSixJ k (RelativeModular.IsGenericSimple k 𝒞 X) d)
      (funext fun τ => ?_)
  exact (sideFamily_eq H ε B (H.tri.side.apply_symm_apply (t, π t (τ.1 0))) (r _).2 τ rfl).symm

/-- An equality of labelled graphs carries the contraction along. -/
theorem labelledContraction_of_eq {K : TetComplex} {L₁ L₂ : K.Tet → TetrahedralLabelling C}
    (h : L₁ = L₂) (h₁ : ∀ t a b hab, RelativeModular.IsGenericSimple k 𝒞 X
      ((L₁ t).edgeEnd a b hab).1) (c₁ : K.IsCoherent L₁)
    (h₂ : ∀ t a b hab, RelativeModular.IsGenericSimple k 𝒞 X ((L₂ t).edgeEnd a b hab).1)
    (c₂ : K.IsCoherent L₂) :
    TetComplex.labelledContraction hC h₁ c₁ = TetComplex.labelledContraction hC h₂ c₂ := by
  subst h
  rfl

variable {Φ : H.Colouring G} (A : RelativeModular.RepresentativeSystem k 𝒞 X)

/-- The states are the labellings by labels of the degrees seen from the tails. -/
theorem mem_states_iff (hΦ : Φ.IsAdmissible X) (c : H.tri.Edge → C) :
    c ∈ H.states Φ ε A ↔
      ∀ e, c e ∈ degreeLabels A ((toColouring H Φ hπ).value e (tailVertex H ε e)) := by
  have key : ∀ t a b, a ≠ b → ε.forward t a b = true →
      (toColouring H Φ hπ).value (edgeOf H.tri t a b) (tailVertex H ε (edgeOf H.tri t a b)) =
        Φ.value t a b := by
    intro t a b hab hf
    rw [forward_eq_decide H ε hab, decide_eq_true_eq] at hf
    rw [← hf, toColouring_value H Φ hπ t hab]
  rw [mem_states_iff_degreeLabels hΦ]
  refine ⟨fun hc e => ?_, fun hc t a b hab hf => ?_⟩
  · obtain ⟨t, a, b, hab, hf, rfl⟩ := exists_forward H ε e
    have := hc t a b hab hf
    simp only [HTriangulation.edgeBetween, ← edgeOf_eq hab] at this ⊢
    rwa [key t a b hab hf]
  · have := hc (edgeOf H.tri t a b)
    rw [key t a b hab hf] at this
    simpa only [HTriangulation.edgeBetween, ← edgeOf_eq hab] using this

include hC in
/-- The state sum is the sum over the labels at the tails of the weighted contractions. -/
theorem stateSum_eq_sum_labelledContraction {b : C → k}
    (hb : RelativeModular.IsStateSumWeight k 𝒞 X b) (hΦ : Φ.IsAdmissible X)
    (B : ∀ c ∈ H.states Φ ε A, H.FaceBases k 𝒞 X d c ε π) (F : (H.tri.Edge → C) → k)
    (hF : ∀ c, c ∈ H.states Φ ε A →
      ∀ (hgen : ∀ t a b h, RelativeModular.IsGenericSimple k 𝒞 X
          (((toTetComplex H hπ).labelling (tailVertex H ε) (tailVertex_mem H ε) c t).edgeEnd
            a b h).1),
        F c = TetComplex.labelledContraction (K := toTetComplex H hπ) hC hgen
          ((toTetComplex H hπ).isCoherent_labelling _ _ c)) :
    H.stateSum o d b Φ hΦ ε π hπ A B hC.1 hb =
      ∑ c ∈ Fintype.piFinset fun e =>
          degreeLabels A ((toColouring H Φ hπ).value e (tailVertex H ε e)),
        (∏ e, if e ∈ H.linkEdges then b (c e) else d (c e)) * F c := by
  simp only [HTriangulation.stateSum, if_pos (And.intro hC.toIsRelativeSpherical hb)]
  have hs : H.states Φ ε A = ↑(Fintype.piFinset fun e =>
      degreeLabels A ((toColouring H Φ hπ).value e (tailVertex H ε e))) :=
    Set.ext fun c => (mem_states_iff H ε hπ A hΦ c).trans
      (Fintype.mem_piFinset.symm.trans Finset.mem_coe.symm)
  refine (finsum_congr (g := fun c : H.states Φ ε A =>
    (∏ e, if e ∈ H.linkEdges then b (c.1 e) else d (c.1 e)) * F c.1) fun ⟨c, hcs⟩ => ?_).trans
      ((finsum_set_coe_eq_finsum_mem
        (f := fun c : H.tri.Edge → C =>
          (∏ e, if e ∈ H.linkEdges then b (c e) else d (c e)) * F c) _).trans
        (by rw [hs]; exact finsum_mem_coe_finset _ _))
  have hgen := isGenericSimple_of_mem_states hΦ hcs
  refine congrArg (_ * ·) ((sum_prod_modifiedSixJ_eq H ε hπ hC (B c hcs) (fun t a b h => hgen _)
    ?_).trans ((hF c hcs fun t a b h => hgen _).trans
      (labelledContraction_of_eq hC (funext (labelling_eq H ε hπ c)) _ _ _ _)).symm)
  rw [← funext (labelling_eq H ε hπ c)]
  exact (toTetComplex H hπ).isCoherent_labelling _ _ c

end SpineCalculus

end
