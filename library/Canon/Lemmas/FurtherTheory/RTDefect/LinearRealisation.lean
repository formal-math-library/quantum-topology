/-
Realisations of subdivided complexes.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.BarycentricChange
import Canon.Lemmas.FurtherTheory.RTDefect.Carrier
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace
import Canon.Lemmas.Triangulation.Amalgam

/-!
# Subdivisions of realised complexes

If a complex triangulates an oriented manifold, then so does every complex that is mapped to it by
an isomorphism linear on simplices, a subdivision of it: every point keeps its place.

## Main results

* `FurtherTheory.RTDefect.exists_isRealisation_of_linear`: this statement.
-/

open scoped Manifold ContDiff
open Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect AbstractSimplicialComplex
open FieldTheoryResults.RTDefect (realise realise_eq)

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P R : StratifiedComplex L c}

/-- The space of a complex is the realisation of the complex of its simplices, their vertices
numbered in order. -/
theorem exists_spaceComplex (R : StratifiedComplex L c) :
    ∃ (m : ℕ) (K : AbstractSimplicialComplex (Fin m)) (v : Fin m → ℕ)
      (φ : R.Space ≃ₜ K.stdRealization), StrictMono v ∧ univ.image v = R.vertexFinset ∧
      (∀ s, s ∈ K.faces ↔ s.image v ∈ R.faces) ∧ ∀ x i, (φ x).1 i = x.1 (v i) := by
  classical
  let v : Fin R.vertexFinset.card → ℕ := R.vertexFinset.orderEmbOfFin rfl
  have hv : StrictMono v := (R.vertexFinset.orderEmbOfFin rfl).strictMono
  have hV : univ.image v = R.vertexFinset := image_orderEmbOfFin_univ _ _
  have hrange : Set.range v = R.vertexFinset := range_orderEmbOfFin _ _
  have hsub : ∀ t ∈ R.faces, (t : Set ℕ) ⊆ Set.range v := fun t ht =>
    hrange ▸ coe_subset.2 (subset_vertexFinset ht)
  let K : AbstractSimplicialComplex (Fin R.vertexFinset.card) :=
    { faces := {s | s.image v ∈ R.faces}
      isRelLowerSet_faces := fun {s} hs => ⟨image_nonempty.1 (nonempty_of_mem_faces hs),
        fun t hts ht => R.isSome_of_subset hs (image_subset_image hts) (ht.image v)⟩
      singleton_mem := fun i => by
        show ({i} : Finset _).image v ∈ R.faces
        rw [image_singleton]
        exact R.finite_vertices.mem_toFinset.1 (hrange.le ⟨i, rfl⟩) }
  have hmem : ∀ x : R.Space, (fun i => x.1 (v i)) ∈ K.stdRealization := fun x => by
    have him : (univ.filter (v · ∈ R.support x.1)).image v = R.support x.1 := Finset.ext fun p =>
      ⟨fun hp => by
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hp
        exact (mem_filter.1 hi).2, fun hp => by
        obtain ⟨i, rfl⟩ := hsub _ x.2.2.2.1 hp
        exact mem_image_of_mem v (mem_filter.2 ⟨mem_univ i, hp⟩)⟩
    refine Set.mem_biUnion (show (univ.filter (v · ∈ R.support x.1)).image v ∈ R.faces by
      rw [him]; exact x.2.2.2.1) ⟨⟨fun i => x.2.1 _, ?_⟩, fun i hi => ?_⟩
    · rw [← sum_image (f := x.1) fun _ _ _ _ h => hv.injective h, hV]
      exact x.2.2.2.2
    · exact eq_zero_of_support_subset x subset_rfl fun hs => hi (mem_filter.2 ⟨mem_univ i, hs⟩)
  let f : R.Space → K.stdRealization := fun x => ⟨fun i => x.1 (v i), hmem x⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (funext fun p => ?_), fun z => ?_⟩
    · by_cases hp : p ∈ R.vertexFinset
      · obtain ⟨i, rfl⟩ := hrange.ge hp
        exact congrFun (congrArg Subtype.val h) i
      · rw [x.2.2.1 p hp, y.2.2.1 p hp]
    · obtain ⟨s, hs, hz⟩ := Set.mem_iUnion₂.1 z.2
      have hw : ∀ i, Function.extend v z.1 0 (v i) = z.1 i := hv.injective.extend_apply _ _
      refine ⟨⟨Function.extend v z.1 0, mem_points_of_mem_faces hs (fun p => ?_) (fun p hp => ?_)
        ?_⟩, Subtype.ext (funext hw)⟩
      · by_cases hp : p ∈ Set.range v
        · obtain ⟨i, rfl⟩ := hp
          exact (hw i).symm ▸ hz.1.1 i
        · rw [Function.extend_apply' _ _ _ hp, Pi.zero_apply]
      · by_cases hp' : p ∈ Set.range v
        · obtain ⟨i, rfl⟩ := hp'
          exact (hw i).trans (hz.2 i fun hi => hp (mem_image_of_mem v hi))
        · rw [Function.extend_apply' _ _ _ hp', Pi.zero_apply]
      · rw [sum_image fun _ _ _ _ h => hv.injective h, sum_congr rfl fun i _ => hw i,
          sum_subset (subset_univ s) fun i _ hi => hz.2 i hi]
        exact hz.1.2
  have hc : Continuous f := continuous_induced_rng.2
    (continuous_pi fun i => (continuous_apply (v i)).comp continuous_subtype_val)
  exact ⟨_, K, v, hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf), hv, hV, fun _ => .rfl,
    fun _ _ => rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X] {T : TriangulationB X} {v : Fin T.numVertices → ℕ}
  {o : Manifold.Orientation I X} {d : ℕ}

/-- **Subdivisions of a realised complex are realised**, every point at its place. -/
theorem exists_isRealisation_of_linear (h : IsRealisation P T v o d) (hd : d + c = n)
    (e : Iso R P) {g : ℕ → ℕ → ℝ} (he : ∀ x, (e.toHomeomorph x).1 = evalAt R g x) :
    ∃ (T' : TriangulationB X) (v' : Fin T'.numVertices → ℕ) (h' : IsRealisation R T' v' o d),
      ∀ x, realise h' x = realise h (e.toHomeomorph x) := by
  classical
  obtain ⟨m, K, v', φ, hv', hV, hK, hφ⟩ := exists_spaceComplex R
  obtain ⟨⟨h1, hclass⟩, hv, hfaces, hrange, hsign⟩ := id h
  let T' : TriangulationB X :=
    TriangulationB.ofHomeomorph K (φ.symm.trans (e.toHomeomorph.trans (realise h)))
  let Φ : (Fin m → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun k => ∑ i, g (v' i) (v k) • ContinuousLinearMap.proj i
  have hΦ : ∀ z k, Φ z k = ∑ i, z i * g (v' i) (v k) := fun z k => by simp [Φ, mul_comm]
  have hΦx : ∀ (z : K.stdRealization) k, Φ z.1 k = (e.toHomeomorph (φ.symm z)).1 (v k) :=
    fun z k => by
      rw [hΦ, he, evalAt, ← hV, sum_image fun _ _ _ _ h => hv'.injective h, Finset.sum_apply]
      exact sum_congr rfl fun i _ => by rw [← hφ, φ.apply_symm_apply]; rfl
  have happly : ∀ (z : K.stdRealization) (y : T.complex.stdRealization),
      y.1 = Φ z.1 → T'.toHomeomorph z = T.toHomeomorph y := fun z y hy =>
    realise_eq h _ y fun i => (congrFun hy i).trans (hΦx z i)
  -- a simplex goes into a simplex
  have hcar : ∀ s ∈ K.faces, ∃ σ ∈ T.faces, (σ.image v ∈ P.faces) ∧
      (∀ x : R.Space, R.support x.1 ⊆ s.image v' → P.support (e.toHomeomorph x).1 ⊆ σ.image v) ∧
      ∀ z ∈ closedFace s, Φ z ∈ closedFace σ := fun s hs => by
    obtain ⟨t, ht, hst⟩ := exists_carrier e.toHomeomorph he ((hK s).1 hs)
    obtain ⟨σ, -, rfl⟩ := subset_image_iff.1 (show t ⊆ univ.image v from fun p hp => by
      obtain ⟨i, rfl⟩ := hrange t ht hp
      exact mem_image_of_mem v (mem_univ i))
    refine ⟨σ, (hfaces σ).2 ht, ht, hst, fun z hz => ?_⟩
    set x := φ.symm ⟨z, closedFace_subset_realization K hs hz⟩ with hx
    have hxz : ∀ i, x.1 (v' i) = z i := fun i => by rw [← hφ, hx, φ.apply_symm_apply]
    have hxs : R.support x.1 ⊆ s.image v' := fun p hp => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 (hV.ge (mem_of_mem_filter p hp))
      refine mem_image_of_mem v' (by_contra fun hi => (ne_zero_iff_mem_support x _).2 hp ?_)
      rw [hxz, hz.2 i hi]
    have hΦz : Φ z = fun k => (e.toHomeomorph x).1 (v k) := funext (hΦx ⟨z, _⟩)
    rw [hΦz]
    obtain ⟨_, _, h'⟩ := Set.mem_iUnion₂.1
      (FieldTheoryResults.RTDefect.mem_stdRealization_of_realisation h (e.toHomeomorph x))
    refine ⟨h'.1, fun k hk => eq_zero_of_support_subset _ (hst x hxs) fun hk' => hk ?_⟩
    obtain ⟨l, hl, hlk⟩ := mem_image.1 hk'
    exact hv hlk ▸ hl
  have hΦs : ∀ i, Φ (Pi.single i 1) = fun k => g (v' i) (v k) := fun i => funext fun k => by
    rw [hΦ, sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, one_mul]
  have hrow : ∀ i, ∑ k, g (v' i) (v k) = 1 := fun i => by
    obtain ⟨σ, -, -, -, hσ⟩ := hcar {i} (K.singleton_mem i)
    have := (hσ _ (single_mem_closedFace (mem_singleton_self i))).1.2
    rwa [hΦs] at this
  have hsumΦ : ∀ w, ∑ k, Φ w k = ∑ i, w i := fun w => by
    simp only [hΦ]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => by rw [← mul_sum, hrow, mul_one]
  have hout : ∀ {s : Finset (Fin m)} {σ : Finset (Fin T.numVertices)},
      (∀ z ∈ closedFace s, Φ z ∈ closedFace σ) → ∀ w : Fin m → ℝ, (∀ i, i ∉ s → w i = 0) →
        ∀ k, k ∉ σ → Φ w k = 0 := fun {s σ} hσ w hw k hk => by
    rw [hΦ]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ s
    · have := (hσ _ (single_mem_closedFace hi)).2 k hk
      rw [hΦs] at this
      exact mul_eq_zero_of_right _ this
    · rw [hw i hi, zero_mul]
  -- the map is injective on directions
  have hdir : ∀ s ∈ K.faces, ∀ w : Fin m → ℝ, (∀ i, i ∉ s → w i = 0) → ∑ i, w i = 0 →
      Φ w = 0 → w = 0 := fun s hs w hw hsum h0 => by
    have hpn : ∑ i, (w i)⁺ = ∑ i, (w i)⁻ := by
      rw [← sub_eq_zero, ← sum_sub_distrib, ← hsum]
      exact sum_congr rfl fun i _ => posPart_sub_negPart _
    have hS : 0 ≤ ∑ i, (w i)⁺ := sum_nonneg fun i _ => posPart_nonneg _
    suffices hw0 : ∀ i, (w i)⁺ = (w i)⁻ from funext fun i => by
      rw [← posPart_sub_negPart (w i), hw0, sub_self, Pi.zero_apply]
    rcases hS.eq_or_lt with hS | hS
    · rw [eq_comm, sum_eq_zero_iff_of_nonneg fun i _ => posPart_nonneg _] at hS
      rw [sum_eq_zero hS, eq_comm, sum_eq_zero_iff_of_nonneg fun i _ => negPart_nonneg _] at hpn
      exact fun i => (hS i (mem_univ i)).trans (hpn i (mem_univ i)).symm
    have hz : ∀ u : ℝ → ℝ, (∀ x, 0 ≤ u x) → u 0 = 0 → ∑ i, u (w i) = ∑ i, (w i)⁺ →
        (fun i => (∑ i, (w i)⁺)⁻¹ * u (w i)) ∈ closedFace s := fun u hu h0 hu1 =>
      ⟨⟨fun i => mul_nonneg (inv_nonneg.2 hS.le) (hu _), by
        rw [← mul_sum, hu1, inv_mul_cancel₀ hS.ne']⟩, fun i hi => by simp [hw i hi, h0]⟩
    have hp := hz (·⁺) posPart_nonneg (by simp) rfl
    have hn := hz (·⁻) negPart_nonneg (by simp) hpn.symm
    obtain ⟨σ, hσ, -, -, hsσ⟩ := hcar s hs
    have hpn' : Φ (fun i => (∑ i, (w i)⁺)⁻¹ * (w i)⁺) = Φ fun i => (∑ i, (w i)⁺)⁻¹ * (w i)⁻ := by
      rw [← sub_eq_zero, ← map_sub, show (fun i => (∑ i, (w i)⁺)⁻¹ * (w i)⁺) -
        (fun i => (∑ i, (w i)⁺)⁻¹ * (w i)⁻) = (∑ i, (w i)⁺)⁻¹ • w from funext fun i => by
          simp only [Pi.sub_apply, ← mul_sub, posPart_sub_negPart, Pi.smul_apply, smul_eq_mul],
        map_smul, h0, smul_zero]
    have := T'.toHomeomorph.injective
      ((happly ⟨_, closedFace_subset_realization K hs hp⟩
        ⟨_, closedFace_subset_realization T.complex hσ (hsσ _ hp)⟩ rfl).trans
      (happly ⟨_, closedFace_subset_realization K hs hn⟩
        ⟨_, closedFace_subset_realization T.complex hσ (hsσ _ hp)⟩ hpn').symm)
    exact fun i => mul_left_cancel₀ (inv_ne_zero hS.ne') (congrFun (congrArg Subtype.val this) i)
  refine ⟨T', v', ⟨⟨h1, fun s hs => ?_⟩, hv'.injective, hK, fun t ht p hp => ?_,
    fun a ha hs => ?_⟩, fun x => ?_⟩
  · obtain ⟨σ, hσ, -, -, hsσ⟩ := hcar s hs
    obtain ⟨f, hf, hfc, hfi⟩ := hclass σ hσ
    refine ⟨f ∘ Φ, fun z hz => ?_, hfc.comp Φ.contMDiff.contMDiffOn hsσ,
      fun z hz L hL w hw hsum hLw => ?_⟩
    · exact (hf ⟨_, closedFace_subset_realization _ hσ (hsσ _ hz)⟩ (hsσ _ hz)).trans
        (happly z ⟨Φ z.1, closedFace_subset_realization _ hσ (hsσ _ hz)⟩ rfl).symm
    · have hf' := ((hfc (Φ z) (hsσ z hz)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt
      have heq := TriangulationB.mfderivWithin_eq_on_directions hz hw hsum hL
        (hf'.comp z Φ.hasMFDerivAt.hasMFDerivWithinAt hsσ)
      exact hdir s hs w hw hsum (hfi _ (hsσ z hz) _ hf' (Φ w) (hout hsσ w hw) ((hsumΦ w).trans hsum)
        (heq.symm.trans hLw))
  · obtain ⟨i, -, hi⟩ := mem_image.1 (hV.ge (subset_vertexFinset ht hp))
    exact ⟨i, hi⟩
  · set t := univ.image (v' ∘ a) with htdef
    have htc : t.card = d + 1 := by
      rw [htdef, card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin]
    have htf : t ∈ R.faces := by
      rw [htdef, ← image_image]
      exact (hK _).1 hs
    have hai : Function.Injective a := fun i j h => ha.injective (congrArg v' h)
    obtain ⟨σ, hσ, hσP, hcarσ, hsσ⟩ := hcar _ hs
    -- weights on the listed vertices
    let A : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
      Fintype.linearCombination ℝ fun i => (Pi.single (a i) 1 : Fin m → ℝ)
    have hA : ∀ w, A w = ∑ i, w i • (Pi.single (a i) 1 : Fin m → ℝ) :=
      Fintype.linearCombination_apply ℝ _
    have hAa : ∀ w i, A w (a i) = w i := fun w i => by
      simp [hA, Finset.sum_apply, Pi.single_apply, hai.eq_iff]
    have hAout : ∀ w j, j ∉ univ.image a → A w j = 0 := fun w j hj => by
      rw [hA, Finset.sum_apply]
      refine sum_eq_zero fun i _ => ?_
      have hji : j ≠ a i := fun h => hj (h.symm ▸ mem_image_of_mem a (mem_univ i))
      simp [hji]
    have hΦA : ∀ w k, Φ (A w) k = ∑ i, w i * g (v' (a i)) (v k) := fun w k => by
      simp [hA, hΦs, Finset.sum_apply]
    have hinj : ∀ w, (∀ k ∈ σ, Φ (A w) k = 0) → w = 0 := fun w hw => by
      have h0 : Φ (A w) = 0 := funext fun k =>
        if hk : k ∈ σ then hw k hk else hout hsσ _ (hAout w) k hk
      have := hdir _ hs (A w) (hAout w) (by rw [← hsumΦ, h0]; simp) h0
      exact funext fun i => by rw [← hAa w i, this]; rfl
    -- so the simplex that holds the listed one has its dimension
    have hσc : (σ.image v).card = d + 1 := by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hσP
      refine le_antisymm (by have := P.card_le hx; have := x.1.is_le; omega) ?_
      let B : (Fin (d + 1) → ℝ) →ₗ[ℝ] (σ → ℝ) :=
        LinearMap.pi fun k => LinearMap.proj k.1 ∘ₗ Φ.toLinearMap ∘ₗ A
      have := LinearMap.finrank_le_finrank_of_injective (f := B)
        ((injective_iff_map_eq_zero B).2 fun w hw => hinj w fun k hk => congrFun hw ⟨k, hk⟩)
      rw [card_image_of_injective _ hv]
      simpa using this
    have hcc : ∀ j, ∃ k ∈ σ, v k = (σ.image v).orderEmbOfFin hσc j := fun j =>
      mem_image.1 (orderEmbOfFin_mem _ hσc j)
    choose cc hccσ hcc using hcc
    have hccv : v ∘ cc = (σ.image v).orderEmbOfFin hσc := funext hcc
    have hccim : univ.image cc = σ := image_injective hv <| by
      rw [image_image, hccv, image_orderEmbOfFin_univ]
    have hold := hsign cc (hccv ▸ ((σ.image v).orderEmbOfFin hσc).strictMono) (hccim ▸ hσ)
    rw [hccv, image_orderEmbOfFin_univ] at hold
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun i j => g (v' (a i)) (v (cc j))
    have hMdet : M.det ≠ 0 := fun h0 => by
      obtain ⟨w, hw, hwM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
      refine hw (hinj w fun k hk => ?_)
      obtain ⟨j, -, rfl⟩ := mem_image.1 (hccim.ge hk)
      exact (hΦA w _).trans (congrFun hwM j)
    have hTop : ∀ {Q : StratifiedComplex L c} {s : Finset ℕ}, s ∈ Q.faces → s.card = d + 1 →
        Q.IsTop s := fun {Q s} hs hc => by
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨x, hx, by have := Q.card_le hx; have := x.1.is_le; omega⟩
    have hta : v' ∘ a = t.orderEmbOfFin htc :=
      orderEmbOfFin_unique htc (fun i => mem_image_of_mem _ (mem_univ i)) ha
    have hp : ∀ i, ∃ x : R.Space, x.1 = Pi.single (v' (a i)) 1 ∧
        (e.toHomeomorph x).1 = g (v' (a i)) := fun i => by
      obtain ⟨x, hx, hx'⟩ := exists_vertexPoint
        (mem_vertices_of_mem htf (mem_image_of_mem (v' ∘ a) (mem_univ i)))
      exact ⟨x, hx, (he x).trans (hx' g)⟩
    choose p hp hep using hp
    have hsupp : ∀ i, R.support (p i).1 ⊆ t := fun i q hq => by
      have := (ne_zero_iff_mem_support (p i) q).2 hq
      rw [hp] at this
      obtain rfl : q = v' (a i) := by_contra fun h => this (Pi.single_eq_of_ne h _)
      exact mem_image_of_mem (v' ∘ a) (mem_univ i)
    have hd1 : frameDet t htc (fun i => (p i).1) = 1 := by
      rw [frameDet, show (Matrix.of fun i j => (p i).1 (t.orderEmbOfFin htc j)) = 1 from ?_,
        Matrix.det_one]
      ext i j
      rw [Matrix.of_apply, hp, ← hta, Matrix.one_apply]
      simp [Pi.single_apply, hv'.injective.eq_iff, hai.eq_iff, eq_comm]
    have hd2 : frameDet (σ.image v) hσc (fun i => (e.toHomeomorph (p i)).1) = M.det := by
      simp only [frameDet, hep, ← hcc]
      rfl
    have hor := e.orientation_eq t (σ.image v) (d + 1) htc hσc p (hTop htf htc) (hTop hσP hσc) hsupp
      (fun i => hcarσ _ (by rw [image_image]; exact hsupp i)) ?_ (by rw [hd1]; exact one_ne_zero)
      (by rw [hd2]; exact hMdet)
    · rw [hd1, hd2, mul_one] at hor
      have hci : Function.Injective cc := fun i j h =>
        ((σ.image v).orderEmbOfFin hσc).injective (by rw [← hcc, ← hcc, h])
      refine hasSimplexSign_of_barycentric hold hai hs M
        (fun i j => (hep i).subst (motive := fun f : ℕ → ℝ => 0 ≤ f (v (cc j)))
          ((e.toHomeomorph (p i)).2.1 _)) (fun i => ?_)
        (fun b b' hm hm' hb => happly _ _ (funext fun k => ?_)) (by linarith)
      · rw [← hrow (a i), ← sum_subset (subset_univ σ) fun k _ hk => ?_, ← hccim,
          sum_image fun _ _ _ _ h => hci h]
        · rfl
        · rw [← congrFun (hΦs (a i)) k]
          exact (hsσ _ (single_mem_closedFace (mem_image_of_mem a (mem_univ i)))).2 k hk
      · have hmap : ∀ {l : ℕ} (f : Fin (d + 1) → Fin l) (b : stdSimplex ℝ (Fin (d + 1)))
            (k : Fin l), (stdSimplex.map f b : Fin l → ℝ) k =
              ∑ i, b.1 i * (Pi.single (f i) 1 : Fin l → ℝ) k := by
          intro l f b k
          simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Pi.single_apply,
            mul_ite, mul_one, mul_zero, ← sum_filter, eq_comm]
          rfl
        have hab : (stdSimplex.map a b : Fin m → ℝ) = A b.1 := funext fun k => by
          rw [hmap, hA, Finset.sum_apply]
          rfl
        show (stdSimplex.map cc b' : Fin T.numVertices → ℝ) k = Φ (stdSimplex.map a b) k
        rw [hab, hmap]
        by_cases hk : k ∈ σ
        · obtain ⟨j, -, rfl⟩ := mem_image.1 (hccim.ge hk)
          rw [hΦA, sum_eq_single j (fun l _ hl => by
            rw [Pi.single_eq_of_ne (hci.ne hl.symm), mul_zero]) (by simp), Pi.single_eq_same,
            mul_one]
          exact hb j
        · rw [hout hsσ _ (hAout _) k hk]
          refine sum_eq_zero fun j _ => ?_
          have hkj : k ≠ cc j := fun h => hk (h.symm ▸ hccσ j)
          rw [Pi.single_eq_of_ne hkj, mul_zero]
    · intro w hw
      have hmem : ∑ i, w i • (p i).1 ∈ R.points := by
        refine mem_points_of_mem_faces htf (fun q => ?_) (fun q hq => ?_) ?_
        · rw [Finset.sum_apply]
          exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((p i).2.1 q)
        · rw [Finset.sum_apply]
          exact sum_eq_zero fun i _ =>
            mul_eq_zero_of_right _ (eq_zero_of_support_subset (p i) (hsupp i) hq)
        · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [sum_comm, ← hw.2]
          exact sum_congr rfl fun i _ => by
            rw [← mul_sum, sum_eq_one R (p i) (subset_vertexFinset htf) (hsupp i), mul_one]
      refine ⟨⟨_, hmem⟩, rfl, ?_⟩
      simp only [he, evalAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_smul, smul_sum,
        smul_smul]
      exact sum_comm
  · refine (realise_eq (T := T') (v := v') _ x (φ x) (hφ x)).trans ?_
    show realise h (e.toHomeomorph (φ.symm (φ x))) = _
    rw [φ.symm_apply_apply]

end FurtherTheory.RTDefect

end
