/-
Glued regions bounded by one torus.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.OuterLink
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.TorusType

/-!
# Glued regions bounded by one torus

A region that is left of a glued space after some open cells are left out, and that is a compact
domain in three-space bounded by a torus, has one cell left out, round which the triangles make a
torus; the triangles round each other last vertex make a sphere.

## Main results

* `FurtherTheorems.WalkerWang.sum_genus_eq_one`: the genera round the last vertices add up to one.
-/

open Function LatticeConjectures LatticeConjectures.SimplexGluing Set Topology

namespace FurtherTheorems.WalkerWang

variable {Φ : Type*} {c : Fin 4 → Φ → Φ} {O : Set Φ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (hE : Module.finrank ℝ E = 3) {A : Set E} (e : keptPart c O ≃ₜ A)

include hE in
/-- A point with a chart of three-space inside the region goes to the interior of the domain. -/
theorem apply_mem_interior {U : Set (Space c)} (hU : IsOpen U) (hUO : U ⊆ keptPart c O)
    {b : EuclideanSpace ℝ (Fin 3) → Space c} (hb : IsOpenEmbedding b) {y : Space c} (hy : y ∈ U)
    (hyb : y ∈ range b) : (e ⟨y, hUO hy⟩ : E) ∈ interior A := by
  classical
  let W : Set (EuclideanSpace ℝ (Fin 3)) := b ⁻¹' U
  let G : EuclideanSpace ℝ (Fin 3) → E := fun v => if h : b v ∈ U then e ⟨b v, hUO h⟩ else 0
  have hG : ∀ v (h : b v ∈ U), G v = e ⟨b v, hUO h⟩ := fun v h => dif_pos h
  have hGc : ContinuousOn G W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp (e.continuous.comp
      ((hb.continuous.comp continuous_subtype_val).subtype_mk fun v : W => hUO v.2))).congr
        fun v => (hG v v.2).symm
  have hGi : InjOn G W := fun v hv w hw h => by
    rw [hG v hv, hG w hw] at h
    exact hb.injective (congrArg Subtype.val (e.injective (Subtype.ext h)))
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E by simp [hE])
    (hU.preimage hb.continuous) hGc hGi
  refine interior_maximal ?_ hopen ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [hG v hv]
    exact (e _).2
  · obtain ⟨v, rfl⟩ := hyb
    exact ⟨v, hy, hG v hy⟩

include hE in
/-- A point inside the region that goes to the interior of the domain has a chart of
three-space. -/
theorem exists_chart_of_mem_interior {U : Set (Space c)} (hU : IsOpen U) (hUO : U ⊆ keptPart c O)
    {y : Space c} (hy : y ∈ U) (hint : (e ⟨y, hUO hy⟩ : E) ∈ interior A) :
    ∃ b : EuclideanSpace ℝ (Fin 3) → Space c, IsOpenEmbedding b ∧ y ∈ range b := by
  have hopen : IsOpen {x : A | (e.symm x : Space c) ∈ U} :=
    hU.preimage (continuous_subtype_val.comp e.symm.continuous)
  obtain ⟨W, hW, hWA⟩ := isOpen_induced_iff.1 hopen
  have hyW : (e ⟨y, hUO hy⟩ : E) ∈ W := by
    change e ⟨y, hUO hy⟩ ∈ Subtype.val ⁻¹' W
    rw [hWA]
    change (e.symm (e _) : Space c) ∈ U
    rwa [e.symm_apply_apply]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hW.inter isOpen_interior) _ ⟨hyW, hint⟩
  let B := OpenPartialHomeomorph.univBall (e ⟨y, hUO hy⟩ : E) ρ
  let ℓ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have hθ : IsOpenEmbedding (B ∘ ℓ) :=
    (B.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)).comp
      ℓ.toHomeomorph.isOpenEmbedding
  have hθW : ∀ v, B (ℓ v) ∈ W ∩ interior A := fun v => hball <|
    OpenPartialHomeomorph.univBall_target (e ⟨y, hUO hy⟩ : E) hρ ▸
      B.map_source (OpenPartialHomeomorph.univBall_source (e ⟨y, hUO hy⟩ : E) ρ ▸ mem_univ _)
  have hθA : ∀ v, B (ℓ v) ∈ A := fun v => interior_subset (hθW v).2
  let b : EuclideanSpace ℝ (Fin 3) → Space c := fun v => e.symm ⟨B (ℓ v), hθA v⟩
  have hbU : ∀ v, b v ∈ U := fun v => by
    have h : (⟨B (ℓ v), hθA v⟩ : A) ∈ {x : A | (e.symm x : Space c) ∈ U} := hWA ▸ (hθW v).1
    exact h
  have hbc : Continuous b :=
    continuous_subtype_val.comp (e.symm.continuous.comp (hθ.continuous.subtype_mk hθA))
  have hbi : Injective b := fun v w h => hθ.injective
    (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
  refine ⟨b, IsOpenEmbedding.of_continuous_injective_isOpenMap hbc hbi fun V hV => ?_, 0, ?_⟩
  · obtain ⟨V', hV', hV'A⟩ := isOpen_induced_iff.1
      (((hθ.isOpenMap V hV).preimage continuous_subtype_val).preimage e.continuous)
    have h : b '' V = U ∩ V' := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨hbU v, ?_⟩
        have h : e.symm ⟨B (ℓ v), hθA v⟩ ∈ Subtype.val ⁻¹' V' := by
          rw [hV'A, mem_preimage, e.apply_symm_apply]
          exact ⟨v, hv, rfl⟩
        exact h
      · rintro ⟨hz, hzV⟩
        have h : (⟨z, hUO hz⟩ : keptPart c O) ∈ Subtype.val ⁻¹' V' := hzV
        rw [hV'A] at h
        obtain ⟨v, hv, hvz⟩ := h
        refine ⟨v, hv, ?_⟩
        have : (⟨B (ℓ v), hθA v⟩ : A) = e ⟨z, hUO hz⟩ := Subtype.ext hvz
        simp only [b, this, e.symm_apply_apply]
    rw [h]
    exact hU.inter hV'
  · have : (⟨B (ℓ 0), hθA 0⟩ : A) = e ⟨y, hUO hy⟩ := Subtype.ext (by
      simp [B])
    simp only [b, this, e.symm_apply_apply]

/-- The open cell round the last vertex of a flag. -/
def openCell (c : Fin 4 → Φ → Φ) (f : Φ) : Set (Space c) :=
  {y | 0 < cellCoordinate c {3} (Quotient.mk _ f) y}

/-- It is open. -/
theorem isOpen_openCell (f : Φ) : IsOpen (openCell c f) :=
  isOpen_lt continuous_const (continuous_cellCoordinate c _ _)

/-- Its points have a positive last coordinate and a flag of the class. -/
theorem mk_mem_openCell_iff (f g : Φ) (t : stdSimplex ℝ (Fin 4)) :
    mk c g t ∈ openCell c f ↔ changeSetoid c {i | i ≠ 3} g f ∧ 0 < t.1 3 := by
  classical
  have hS : {i : Fin 4 | i ∉ ({3} : Finset (Fin 4))} = {i | i ≠ 3} := by
    ext i
    simp
  change 0 < cellCoordinate c {3} _ _ ↔ _
  rw [cellCoordinate_mk, Finset.prod_singleton]
  split_ifs with h
  · exact ⟨fun hpos => ⟨hS ▸ Quotient.exact h, hpos⟩, fun hpos => hpos.2⟩
  · refine ⟨fun hpos => absurd hpos (lt_irrefl 0), fun hpos => absurd (Quotient.sound ?_) h⟩
    exact hS ▸ hpos.1

variable (hO : ∀ i ≠ 3, ∀ f, c i f ∈ O ↔ f ∈ O)

include hO in
/-- If it is not left out, all of it is kept. -/
theorem openCell_subset_keptPart {f : Φ} (hf : f ∉ O) : openCell c f ⊆ keptPart c O := by
  intro y hy
  obtain ⟨g, t, rfl⟩ := exists_mk_eq c y
  obtain ⟨hg, -⟩ := (mk_mem_openCell_iff f g t).1 hy
  exact (mk_mem_keptPart_iff hO g t).2 fun h =>
    absurd ((mem_iff_of_changeSetoid hO (by simp) hg).1 h) hf

variable (hA : IsClosed A) (hchart : ∀ (f : Φ) (t : stdSimplex ℝ (Fin 4)), t.1 3 < 1 →
    ∃ b : EuclideanSpace ℝ (Fin 3) → Space c, IsOpenEmbedding b ∧ mk c f t ∈ range b)
  (hper : ∀ x ∈ frontier A, ∀ W, IsOpen W → x ∈ W → ∃ x' ∈ frontier A, x' ∈ W ∧ x' ≠ x)

include hE hA hO hchart hper in
/-- If the points other than the last vertices have charts, and the frontier of the domain has no
isolated points, then no point of a cell that is kept goes to the frontier. -/
theorem apply_notMem_frontier {f : Φ} (hf : f ∉ O) {y : Space c} (hy : y ∈ openCell c f) :
    (e ⟨y, openCell_subset_keptPart hO hf hy⟩ : E) ∉ frontier A := by
  have hcentre : ∀ z (hz : z ∈ openCell c f),
      (e ⟨z, openCell_subset_keptPart hO hf hz⟩ : E) ∈ frontier A → coordinate 3 z = 1 := by
    intro z hz hfr
    obtain ⟨g, t, rfl⟩ := exists_mk_eq c z
    refine le_antisymm (stdSimplex.le_one t 3) (not_lt.1 fun h => hfr.2 ?_)
    obtain ⟨b, hb, hzb⟩ := hchart g t h
    exact apply_mem_interior hE e (isOpen_openCell f) _ hb hz hzb
  intro hfr
  have hopen : IsOpen {x : A | (e.symm x : Space c) ∈ openCell c f} :=
    (isOpen_openCell f).preimage (continuous_subtype_val.comp e.symm.continuous)
  obtain ⟨W, hW, hWA⟩ := isOpen_induced_iff.1 hopen
  have hyW : e ⟨y, openCell_subset_keptPart hO hf hy⟩ ∈ Subtype.val ⁻¹' W := by
    rw [hWA]
    change (e.symm (e _) : Space c) ∈ openCell c f
    rwa [e.symm_apply_apply]
  obtain ⟨x', hx', hx'W, hne⟩ := hper _ hfr W hW hyW
  have hx'A : (⟨x', hA.frontier_subset hx'⟩ : A) ∈ {x : A | (e.symm x : Space c) ∈ openCell c f} :=
    hWA ▸ hx'W
  refine hne (congrArg Subtype.val (?_ : (⟨x', hA.frontier_subset hx'⟩ : A) = e ⟨y, _⟩))
  rw [← e.symm_apply_eq]
  refine Subtype.ext ?_
  have h := hcentre y hy hfr
  have h' := hcentre _ hx'A (by
    change (e (e.symm _) : E) ∈ frontier A
    rwa [e.apply_symm_apply])
  obtain ⟨g, t, rfl⟩ := exists_mk_eq c y
  obtain ⟨g', t', hg'⟩ := exists_mk_eq c (e.symm ⟨x', hA.frontier_subset hx'⟩ : Space c)
  have hx'c : mk c g' t' ∈ openCell c f := hg' ▸ hx'A
  rw [← hg'] at h' ⊢
  rw [coordinate_mk] at h h'
  refine (mk_eq_iff c _ _ _ _).2 ⟨Subtype.ext (funext fun i => ?_), changeSetoid_mono c
    (fun i hi => eq_zero_of_last_eq_one h' hi) ?_⟩
  · by_cases hi : i = 3
    · subst hi
      exact h'.trans h.symm
    · exact (eq_zero_of_last_eq_one h' hi).trans (eq_zero_of_last_eq_one h hi).symm
  · exact (changeSetoid c _).trans ((mk_mem_openCell_iff f g' t').1 hx'c).1
      ((changeSetoid c _).symm ((mk_mem_openCell_iff f g t).1 hy).1)

variable [Finite Φ] {K : Quotient (changeSetoid c {i | i ≠ 3})}

include hE hO hA hchart hper e in
/-- Round a last vertex whose cell is kept the triangles make a sphere. -/
theorem genus_eq_zero_of_out_notMem (hK : K.out ∉ O) {g : ℕ}
    (hg : Surface.IsOfType (Link c K) g 0 0) : g = 0 := by
  let t : stdSimplex ℝ (Fin 4) := ⟨Pi.single 3 1, single_mem_stdSimplex ℝ 3⟩
  have ht : t.1 3 = 1 := Pi.single_eq_same (M := fun _ => ℝ) 3 1
  have hy : mk c K.out t ∈ openCell c K.out :=
    (mk_mem_openCell_iff _ _ _).2 ⟨(changeSetoid c _).refl _, ht ▸ one_pos⟩
  have hint : (e ⟨mk c K.out t, openCell_subset_keptPart hO hK hy⟩ : E) ∈ interior A := by
    by_contra h
    refine apply_notMem_frontier hE e hO hA hchart hper hK hy ?_
    rw [hA.frontier_eq]
    exact ⟨(e _).2, h⟩
  obtain ⟨b, hb, hyb⟩ := exists_chart_of_mem_interior hE e (isOpen_openCell K.out) _ hy hint
  have hnull : ∀ a : Bruschlinsky.H1 (Link c K), a = 0 := fun a => by
    obtain ⟨φ, rfl⟩ := Bruschlinsky.cls_surjective a
    exact Bruschlinsky.cls_eq_zero_iff.2
      (Checks.CellulationManifold.isNull_of_chart φ hb K.out_eq ht hyb)
  have : Subsingleton (Bruschlinsky.H1 (Link c K)) :=
    ⟨fun a b => (hnull a).trans (hnull b).symm⟩
  have h1 := hg.finrank_H1.2.2 rfl
  rw [Module.finrank_zero_of_subsingleton] at h1
  omega

variable (hinv : ∀ i, Involutive (c i)) (hcl : A ⊆ closure (interior A))
  (T : Circle × Circle ≃ₜ frontier A)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
include T in
/-- A torus is planar everywhere. -/
theorem isPlanarAt_frontier (y : frontier A) : Surface.IsPlanarAt y := by
  rw [← T.apply_symm_apply y]
  exact (Surface.isPlanarAt_homeomorph_iff T).2 (Surface.isPlanarAt_circle_prod_circle _)

include hE hO hA hinv hcl T in
/-- Round a last vertex whose cell is left out the triangles make the whole frontier. -/
theorem exists_homeomorph_frontier (hK : ∀ f, Quotient.mk _ f = K → f ∈ O) {g : ℕ}
    (hg : Surface.IsOfType (Link c K) g 0 0) :
    ∃ ψ : Link c K ≃ₜ frontier A, ∀ z, (ψ z : E) = domainBase e K z := by
  have hT := isPlanarAt_frontier T
  have hinj := injective_domainBase hO hinv hK hE hA hcl e hg.isPlanarAt_of_closed hT
  let ψ : Link c K → frontier A := fun z =>
    ⟨domainBase e K z, domainBase_mem_frontier hO hinv hK hE hA e z⟩
  have hψ : Continuous ψ := (continuous_subtype_val.comp (continuous_domainBase e)).subtype_mk _
  have hψi : Injective ψ := fun z z' h => hinj (Subtype.ext (Subtype.mk_eq_mk.1 h))
  have hopen : IsOpen (range ψ) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨z, rfl⟩
    obtain ⟨φ, hφ, hφ0, -⟩ := (hg.isPlanarAt_of_closed z).exists_isOpenEmbedding_complex
      Filter.univ_mem
    have := Surface.isOpenEmbedding_of_injective_of_isPlanarAt hT (hψ.comp hφ.continuous)
      (hψi.comp hφ.injective)
    refine Filter.mem_of_superset (this.isOpen_range.mem_nhds ⟨0, ?_⟩) (range_comp_subset_range _ _)
    rw [comp_apply, hφ0]
  have : ConnectedSpace (frontier A) := T.surjective.connectedSpace T.continuous
  have : Nonempty (Link c K) := ⟨mk _ ⟨K.out, K.out_eq⟩ ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩
  have hsurj : Surjective ψ := range_eq_univ.1
    (IsClopen.eq_univ ⟨(isCompact_range hψ).isClosed, hopen⟩ (range_nonempty ψ))
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ ⟨hψi, hsurj⟩) hψ,
    fun z => rfl⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
include T in
/-- A torus has no isolated points. -/
theorem exists_mem_frontier_ne {x : E} (hx : x ∈ frontier A) {W : Set E} (hW : IsOpen W)
    (hxW : x ∈ W) : ∃ x' ∈ frontier A, x' ∈ W ∧ x' ≠ x := by
  obtain ⟨y, hy, hne⟩ := (isPlanarAt_frontier T ⟨x, hx⟩).exists_mem_ne
    ((hW.preimage continuous_subtype_val).mem_nhds hxW)
  exact ⟨y, y.2, hy, fun h => hne (Subtype.ext h)⟩

include hE hO hA hchart hinv hcl T e in
/-- **A region bounded by one torus.**  Let a glued space without some of its open cells be a
compact domain in three-space bounded by a torus.  Then the genera of the surfaces of triangles
round the last vertices add up to one. -/
theorem sum_genus_eq_one [Fintype (Quotient (changeSetoid c {i | i ≠ 3}))]
    {g : Quotient (changeSetoid c {i | i ≠ 3}) → ℕ}
    (hg : ∀ K, Surface.IsOfType (Link c K) (g K) 0 0) : ∑ K, g K = 1 := by
  classical
  have hper : ∀ x ∈ frontier A, ∀ W, IsOpen W → x ∈ W → ∃ x' ∈ frontier A, x' ∈ W ∧ x' ≠ x :=
    fun x hx W hW hxW => exists_mem_frontier_ne T hx hW hxW
  have hout : ∀ K : Quotient (changeSetoid c {i | i ≠ 3}), K.out ∈ O →
      ∀ f, Quotient.mk _ f = K → f ∈ O := fun K hK f hf =>
    (mem_iff_of_changeSetoid hO (by simp) (Quotient.exact (K.out_eq.trans hf.symm))).1 hK
  have hside : ∀ f ∈ O, c 3 f ∉ O := fun f hf =>
    change_three_notMem hO (hinv 3) hE hA e hcl hf
  -- some cell is left out
  obtain ⟨K, hK⟩ : ∃ K : Quotient (changeSetoid c {i | i ≠ 3}), K.out ∈ O := by
    by_contra! hno
    have hall : ∀ f, f ∉ O := fun f hf => hno (Quotient.mk _ f)
      ((mem_iff_of_changeSetoid hO (by simp) (Quotient.exact (Quotient.out_eq _))).2 hf)
    obtain ⟨x, hx⟩ : (frontier A).Nonempty := ⟨_, (T (1, 1)).2⟩
    let y := e.symm ⟨x, hA.frontier_subset hx⟩
    have hy : (e y : E) = x := congrArg Subtype.val (e.apply_symm_apply _)
    obtain ⟨f, t, hft⟩ := exists_mk_eq c y.1
    rcases (t.2.1 3).eq_or_lt with h0 | h0
    · have huniv : univ ⊆ keptPart c O := fun z _ => by
        obtain ⟨g, u, rfl⟩ := exists_mk_eq c z
        exact (mk_mem_keptPart_iff hO g u).2 fun h => absurd h (hall g)
      obtain ⟨b, hb, hyb⟩ := hchart f t (h0 ▸ one_pos)
      exact hx.2 (hy ▸ apply_mem_interior hE e isOpen_univ huniv hb (mem_univ _) (hft ▸ hyb))
    · refine apply_notMem_frontier hE e hO hA hchart hper (hall f) (y := y) ?_ (hy ▸ hx)
      exact hft ▸ (mk_mem_openCell_iff f f t).2 ⟨(changeSetoid c _).refl _, h0⟩
  have hone : ∀ K' : Quotient (changeSetoid c {i | i ≠ 3}), K'.out ∈ O → K' = K := by
    intro K' hK'
    obtain ⟨ψ, hψ⟩ := exists_homeomorph_frontier hE e hO hA hinv hcl T (hout K hK) (hg K)
    obtain ⟨ψ', hψ'⟩ := exists_homeomorph_frontier hE e hO hA hinv hcl T (hout K' hK') (hg K')
    let u : stdSimplex ℝ (Fin 3) := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
    let z : Link c K' := mk _ ⟨K'.out, K'.out_eq⟩ u
    have hz : domainBase e K (ψ.symm (ψ' z)) = domainBase e K' z := Subtype.ext <| by
      rw [← hψ, ← hψ', ψ.apply_symm_apply]
    obtain ⟨f, v, hfv⟩ := exists_mk_eq _ (ψ.symm (ψ' z))
    rw [← hfv] at hz
    obtain ⟨hf, -⟩ := eq_of_mk_coneSimplex_eq (hinv 3) hside hK' (hout K hK f.1 f.2)
      (u := u) (fun _ => by simp [u]) ((domainBase_eq_iff e).1 hz)
    rw [← K'.out_eq, ← hf, f.2]
  obtain ⟨ψ, -⟩ := exists_homeomorph_frontier hE e hO hA hinv hcl T (hout K hK) (hg K)
  rw [Finset.sum_eq_single K (fun K' _ hne => genus_eq_zero_of_out_notMem hE e hO hA hchart hper
    (fun h => hne (hone K' h)) (hg K')) fun h => absurd (Finset.mem_univ K) h]
  exact (hg K).genus_unique (Surface.isOfType_torus.of_homeomorph (T.trans ψ.symm))

end FurtherTheorems.WalkerWang
